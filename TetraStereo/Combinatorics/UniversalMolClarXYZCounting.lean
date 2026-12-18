import TetraStereo.Combinatorics.UniversalMolClarXYZBright

/-! # Exact outcome counts by flipping one right endpoint -/
namespace TetraStereo.Clar.XYZ
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {c : Chart E} {P Q : Drawing E}
  {i j : I} {T : Finset I} {z : Bits I}

omit [Fintype I] in
theorem bright_add (e : c.L j = north (c.R i)) (z : Bits I) :
    bright c (insert i T) z ↔ z (.inr i) ≠ z (.inl j) ∧ bright c T z := by
  refine ⟨fun h => ⟨h i (mem_insert_self ..) j e,fun a ha => h a (mem_insert_of_mem ha)⟩,?_⟩
  rintro ⟨u,v⟩ t l k q
  obtain rfl|n := mem_insert.mp l
  · rwa [c.li (q.trans e.symm)]
  exact v t n k q

omit [Fintype I] in
theorem bright_flip (c : Chart E) (n : i ∉ T) (z : Bits I) :
    bright c T (turn z (.inr i)) ↔ bright c T z := by
  have h (a : I) (p : a ∈ T) : turn z (.inr i) (.inr a) = z (.inr a) :=
    elsewhere _ (by simp;exact fun d => n (d ▸ p))
  simp (config := {contextual := true}) [bright,h,elsewhere]

def flag (c : Chart E) (T : Finset I) (z : Bits I) : ℝ := if bright c T z then 1 else 0
def ways (c : Chart E) (T : Finset I) := ∑ z, flag c T z

theorem twice (e : c.L j = north (c.R i)) (n : i ∉ T) :
    2 * ways c (insert i T) = ways c T := by
  have w : (∑ z, flag c (insert i T) z) =
      ∑ z, flag c (insert i T) (turn z (.inr i)) :=
    Eq.symm (Fintype.sum_equiv (flipAt (.inr i)) _ _ fun _ => rfl)
  rw [two_mul,ways,ways,show (∑ z, flag c (insert i T) z) + _ =
    (∑ z, flag c (insert i T) z) + ∑ z, flag c (insert i T) (turn z (.inr i)) from
    congrArg (_ + ·) w,←sum_add_distrib]
  apply sum_congr rfl
  intro z _
  simp only [flag,bright_add e,bright_flip _ n,at_self,elsewhere _ (show Sum.inl j ≠
    (Sum.inr i : Sites I) by simp)]
  cases z (.inr i) <;> cases z (.inl j) <;> simp

theorem ways_formula (e : available c T) :
    2 ^ T.card * ways c T = 4 ^ Fintype.card I := by
  induction T using Finset.induction_on with
  | empty => simp [ways,flag,bright,pow_add,←mul_pow]
  | @insert i T n ih =>
    obtain ⟨j,f⟩ := e _ (mem_insert_self ..)
    rw [card_insert_of_notMem n,pow_succ,mul_assoc,twice f n]
    exact ih fun a p => e a (mem_insert_of_mem p)

assert_kernel_only ways_formula
end
end TetraStereo.Clar.XYZ
