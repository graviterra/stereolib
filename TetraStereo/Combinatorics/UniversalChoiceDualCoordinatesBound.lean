import TetraStereo.Combinatorics.UniversalChoiceDualCoordinates

/-!
# The same distance cone in an arbitrary real inner product space

Translating one vertex to the origin leaves at most one fewer spanning
vectors than labels. Store orthonormal coordinates on the resulting
finite-dimensional subspace, then pad with zeros. No assumption about
the dimension or completeness of the ambient space is required.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Dual
variable {I M : Type} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem compress [Fintype I] (a : I) (x : I → V) :
    ∃ n ≤ Fintype.card I - 1, ∃ y : I → EuclideanSpace ℝ (Fin n),
      ∀ i j, ‖y i - y j‖ = ‖x i - x j‖ := by
  classical
  let d : {i : I // i ≠ a} → V := fun i => x i - x a
  let S := Submodule.span ℝ (Set.range d)
  haveI : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range d)
  have bound : Module.finrank ℝ S ≤ Fintype.card I - 1 := by
    have h : Fintype.card {i : I // i ≠ a} = Fintype.card I - 1 := by
      simp
    exact (finrank_range_le_card (R := ℝ) d).trans (le_of_eq h)
  have mem (i : I) : x i - x a ∈ S := by
    by_cases h : i = a
    · rw [h,sub_self]
      exact S.zero_mem
    exact Submodule.subset_span ⟨⟨i,h⟩,rfl⟩
  let z (i : I) : S := ⟨_,mem i⟩
  let A := (stdOrthonormalBasis ℝ S).repr
  refine ⟨_,bound,fun i => A (z i),fun i j => ?_⟩
  rw [← map_sub,LinearIsometryEquiv.norm_map]
  change ‖(x i - x a) - (x j - x a)‖ = _
  rw [sub_sub_sub_cancel_right]

variable (edges : M → I × I) (target : I × I) (s : ℝ)

noncomputable def ambient (x : I → V) : (M → ℝ) × ℝ :=
  (fun e => ‖x (edges e).1 - x (edges e).2‖^2,
    s * ‖x target.1 - x target.2‖^2)

omit [InnerProductSpace ℝ V] in
theorem spatial_eq_ambient {n : ℕ} {y : I → EuclideanSpace ℝ (Fin n)} {x : I → V}
    (h : ∀ i j, ‖y i - y j‖ = ‖x i - x j‖) :
    spatial edges target s y = ambient edges target s x := by
  simp only [spatial,ambient,h]

theorem pad {n m : ℕ} (le : n ≤ m) (x : I → EuclideanSpace ℝ (Fin n)) :
    ∃ y : I → EuclideanSpace ℝ (Fin m), spatial edges target s y = spatial edges target s x := by
  let cols := List.ofFn (fun k i => x i k)
  let l := cols ++ List.replicate (m-n) (fun _ : I => (0 : ℝ))
  have len : l.length = m := by simp [l,cols,Nat.add_sub_of_le le]
  suffices ∃ y : I → EuclideanSpace ℝ (Fin l.length),
      spatial edges target s y = spatial edges target s x by
    rwa [len] at this
  refine ⟨fun i => WithLp.toLp 2 fun k => l.get k i,?_⟩
  rw [spatial_sum,spatial_sum edges target s x]
  change ((List.ofFn l.get).map _).sum = _
  have z : scalar edges target s (fun _ => 0) = 0 := by
    ext <;> simp [scalar]
  rw [List.ofFn_get]
  simp only [l,List.map_append,List.sum_append,List.map_replicate,z,List.sum_replicate,
    smul_zero,add_zero,cols]

variable [Fintype I]

theorem ambient_mem (x : I → V) :
    ambient edges target s x ∈ traces (scalar edges target s) := by
  obtain ⟨_,_,y,h⟩ := compress target.1 x
  rw [← spatial_eq_ambient edges target s h]
  exact spatial_mem edges target s y

theorem fixed_ambient (x : I → V) :
    ∃ y : I → EuclideanSpace ℝ (Fin (Fintype.card I - 1)),
      spatial edges target s y = ambient edges target s x := by
  obtain ⟨n,le,z,h⟩ := compress target.1 x
  obtain ⟨y,hy⟩ := pad edges target s le z
  exact ⟨y,hy.trans (spatial_eq_ambient edges target s h)⟩

theorem traces_iff_fixed (p : (M → ℝ) × ℝ) :
    p ∈ traces (scalar edges target s) ↔
      ∃ x : I → EuclideanSpace ℝ (Fin (Fintype.card I - 1)), spatial edges target s x = p := by
  constructor
  · intro h
    obtain ⟨_,x,rfl⟩ := (traces_iff_spatial edges target s p).mp h
    exact fixed_ambient edges target s x
  rintro ⟨x,rfl⟩
  exact spatial_mem edges target s x

assert_kernel_only pad
assert_kernel_only fixed_ambient
assert_kernel_only traces_iff_fixed
assert_kernel_only compress
assert_kernel_only spatial_eq_ambient
assert_kernel_only ambient_mem
end TetraStereo.Combinatorics.Universal.Choice.Dual
