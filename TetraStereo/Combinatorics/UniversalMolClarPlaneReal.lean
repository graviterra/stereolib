import TetraStereo.Combinatorics.UniversalMolClarPlanePhase

/-! # The phase is independent of the matching -/
namespace TetraStereo.Clar.Plane
open Product Quantum Finset
open scoped ComplexConjugate Classical
noncomputable section

variable {V I : Type*}
def Flat (W : Row V) := ∃ (A : Axis) (k : ℂ), det A ≠ 0 ∧ k ≠ 0 ∧
    ∀ i, cross A (W i) = k * conj (cross A (W i))

theorem of_two {A B : Axis} (h : Ortho A) (g : Ortho B)
    {W : Row V} (w : ∀ i, Uses A B (W i)) : Flat W := by
  obtain ⟨k,nk,f⟩ := two h g
  exact ⟨A,k,h.det_ne,nk,fun i => f _ (w i)⟩

theorem Flat.wedges {W : Row V} (w : Flat W) :
    ∃ (t : ℂ) (s : V → ℂ), ∀ i j, conj (wedge (W i) (W j)) =
      t * (s i * s j) * wedge (W i) (W j) := by
  obtain ⟨A,k,n,nk,f⟩ := w
  choose s sx sy using fun i => local_phase nk (f i)
  refine ⟨k * det A / conj (det A),s,fun i j => ?_⟩
  have ne : conj (det A) ≠ 0 := by simp [n]
  apply mul_left_cancel₀ ne
  rw [←map_mul,←plucker A,map_sub,map_mul,map_mul,sx,sy,sy,sx]
  field_simp
  rw [plucker,←mul_assoc]

variable [Fintype I] {W : Row (Sites I)}

theorem Flat.common (w : Flat W) :
    ∃ t : ℂ, ∀ P, conj (dot W (Bonds.bond P)) = t * dot W (Bonds.bond P) := by
  obtain ⟨t,s,f⟩ := w.wedges
  refine ⟨t ^ Fintype.card I * ((∏ j, s (.inl j)) * (∏ i, s (.inr i))),fun P => ?_⟩
  simp only [antisymmetric,map_mul,map_pow,Dimer.d_real,map_prod,f,prod_mul_distrib,
    prod_const,card_univ]
  rw [Equiv.prod_comp P (fun j => s (.inl j))]
  ring

theorem Flat.symm (w : Flat W) (P Q : Equiv.Perm I) :
    form (Bonds.bond P) (Bonds.bond Q) (effect W) =
    form (Bonds.bond Q) (Bonds.bond P) (effect W) := by
  obtain ⟨t,h⟩ := w.common
  rw [form_effect,form_effect,h,h,mul_right_comm]

assert_kernel_only of_two
assert_kernel_only Flat.wedges
assert_kernel_only Flat.common
assert_kernel_only Flat.symm
end
end TetraStereo.Clar.Plane
