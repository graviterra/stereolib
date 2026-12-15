import TetraStereo.Combinatorics.UniversalOrbitTensorRank

/-!
# Finite rank is equivalent to finite Boolean memory

For a Boolean relation on arbitrary sets, a finite row rank r permits
selection of r actual columns distinguishing every pair of distinct rows.
This includes the empty continuation set. In particular there are at most
2^r distinct rows. No ordering of the field or finiteness of the index
sets is assumed.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut
open Set Submodule
variable {X Y : Type} (R : X → Y → Prop) (K : Type) [Field K]

/-- Every finite-dimensional space of functions has a separating coordinate
projection with exactly one coordinate for each dimension. -/
theorem column_projection (E : Submodule K (Y → K)) [FiniteDimensional K E] :
    ∃ p : Fin (Module.finrank K E) → Y,
      ∀ a b : E, (∀ i, a.val (p i) = b.val (p i)) → a = b := by
  let L : Y → Module.Dual K E := fun y => (LinearMap.proj y).comp E.subtype
  have dual : span K (range L) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro v hv
    by_contra! h
    apply hv
    exact Subtype.ext (funext fun y => h (L y) (mem_range_self y))
  have dim : Module.finrank K (span K (range L)) = Module.finrank K E := by
    rw [dual,finrank_top,Subspace.dual_finrank_eq]
  rw [← dim]
  obtain ⟨f,hf,hs,_⟩ := Submodule.exists_fun_fin_finrank_span_eq K (range L)
  choose p hp using hf
  refine ⟨p,fun a b hab => ?_⟩
  apply Subtype.ext
  funext y
  have mem : L y ∈ span K (range f) := by rw [hs]; exact subset_span (mem_range_self y)
  change L y a = L y b
  generalize L y = g at mem ⊢
  induction mem using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨i,rfl⟩ := hg
    rw [← hp i]
    exact hab i
  | zero => rfl
  | add u v _ _ hu hv => simp only [LinearMap.add_apply,hu,hv]
  | smul r u _ hu => simp only [LinearMap.smul_apply,hu]

theorem separating_columns
    (h : FiniteDimensional K (span K (range (incidence R K)))) :
    ∃ p : Fin (Module.finrank K (span K (range (incidence R K)))) → Y,
      ∀ x u, (∀ i, R x (p i) ↔ R u (p i)) → ∀ y, R x y ↔ R u y := by
  classical
  let E := span K (range (incidence R K))
  let v : X → E := fun x => ⟨incidence R K x,subset_span (mem_range_self x)⟩
  obtain ⟨p,sep⟩ := column_projection K E
  refine ⟨p,fun x u e y => ?_⟩
  have he : v x = v u := sep _ _ fun i => by
    change incidence R K x (p i) = incidence R K u (p i)
    simp [incidence,e i]
  have hy : incidence R K x y = incidence R K u y := congrFun (congrArg Subtype.val he) y
  by_cases hx : R x y <;> by_cases hu : R u y <;> simp_all [incidence]

theorem boolean_embedding
    (h : FiniteDimensional K (span K (range (incidence R K)))) :
    Nonempty (↥(range fun x => {y | R x y}) ↪
      Set (Fin (Module.finrank K (span K (range (incidence R K)))))) := by
  obtain ⟨p,sep⟩ := separating_columns R K h
  refine ⟨⟨fun s => p ⁻¹' s.val,?_⟩⟩
  rintro ⟨_,x,rfl⟩ ⟨_,u,rfl⟩ he
  exact Subtype.ext (Set.ext (sep x u (fun i => Set.ext_iff.mp he i)))

theorem row_bound (h : FiniteDimensional K (span K (range (incidence R K)))) :
    Nat.card ↥(range fun x => {y | R x y}) ≤
      2 ^ Module.finrank K (span K (range (incidence R K))) := by
  classical
  obtain ⟨e⟩ := boolean_embedding R K h
  have b := Nat.card_le_card_of_injective e e.injective
  rwa [Nat.card_eq_fintype_card (α := Set (Fin _)),Fintype.card_set,Fintype.card_fin] at b

theorem finite_rows_iff :
    FiniteDimensional K (span K (range (incidence R K))) ↔
      (range fun x => {y | R x y}).Finite := by
  classical
  constructor
  · intro h
    obtain ⟨e⟩ := boolean_embedding R K h
    exact finite_coe_iff.mp (Finite.of_injective e e.injective)
  intro h
  apply FiniteDimensional.span_of_finite
  apply (h.image (fun s : Set Y => fun y => if y ∈ s then (1 : K) else 0)).subset
  rintro _ ⟨x,rfl⟩
  exact ⟨{y | R x y},mem_range_self x,by funext y; simp [incidence]⟩

theorem finite_incidence_iff :
    FiniteDimensional K (span K (range (incidence R K))) ↔
      (range (incidence R K)).Finite := by
  classical
  refine ⟨fun h => ?_,FiniteDimensional.span_of_finite K⟩
  apply (((finite_rows_iff R K).mp h).image
    (fun s : Set Y => fun y => if y ∈ s then (1 : K) else 0)).subset
  rintro _ ⟨x,rfl⟩
  exact ⟨{y | R x y},mem_range_self x,by funext y; simp [incidence]⟩

assert_kernel_only column_projection
assert_kernel_only separating_columns
assert_kernel_only boolean_embedding
assert_kernel_only row_bound
assert_kernel_only finite_rows_iff
assert_kernel_only finite_incidence_iff
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut
