import TetraStereo.Combinatorics.UniversalMolClarXYZIsolation

/-! # A drawing is uniform on the outcomes with opposite bits across its north edges -/
namespace TetraStereo.Clar.XYZ
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
open Product
variable {I : Type*} [Fintype I] {E : I → I → Prop} {c : Chart E} {P Q : Drawing E}
  {i j : I} {T : Finset I} {z : Bits I}

def poles (c : Chart E) (P : Drawing E) := univ.filter (fun i => c.L (P.val i) = north (c.R i))
def available (c : Chart E) (T : Finset I) := ∀ i ∈ T, ∃ j, c.L j = north (c.R i)
def bright (c : Chart E) (T : Finset I) (z : Bits I) :=
  ∀ i ∈ T, ∀ j, c.L j = north (c.R i) → z (.inr i) ≠ z (.inl j)

theorem pole : i ∈ poles c P ↔ c.L (P.val i) = north (c.R i) := by simp [poles]

theorem ready (c : Chart E) (P : Drawing E) : available c (poles c P) :=
  fun _ p => ⟨_,pole.mp p⟩

theorem lit : response c z P ≠ 0 ↔ bright c (poles c P) z := by
  rw [response,Oblique.pattern,prod_ne_zero_iff]
  constructor
  · intro e i p j h
    rw [c.li (h.trans (pole.mp p).symm)]
    exact fun f => e _ (mem_univ i) (zero_same ((colors (P.property i)).mpr (pole.mp p)) f)
  intro t i _
  apply Four.nz
  intro h
  obtain ⟨p,d⟩ := (zeros _ _ _ _).mp h
  have r := (colors (P.property i)).mp p
  exact t _ (pole.mpr r) _ r d

theorem light (c : Chart E) (P : Drawing E) (z : Bits I) :
    size c P z = if bright c (poles c P) z then size c P (anchor I) else 0 := by
  have g : response c (anchor I) P ≠ 0 :=
    prod_ne_zero_iff.mpr (fun _ _ => away (by simp [anchor]))
  simp only [size,code,bond_outcome,norm_mul]
  split
  next h => exact congrArg (_ * ·) (response_mod (lit.mpr h) g)
  next h =>
    have m := of_not_not (mt lit.mp h)
    change _ * ‖response c z P‖ = 0
    rw [m,norm_zero,mul_zero]

omit [Fintype I] in
theorem bright_union (c : Chart E) (S T : Finset I) (z : Bits I) :
    bright c (S ∪ T) z ↔ bright c S z ∧ bright c T z := by
  simp [bright,or_imp,forall_and]

assert_kernel_only light
end
end TetraStereo.Clar.XYZ
