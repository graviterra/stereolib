import TetraStereo.Combinatorics.UniversalMolClarOrbitRows

/-! # A fixed subset of right spins read at positive X -/
namespace TetraStereo.Clar.Packed
open Matching Columns Finset MvPolynomial Stripe
open scoped Classical
noncomputable section
variable {n : ℕ} {g : Patch (Fin (n+1))} {w : Tests (n+1)}
  {a b c d : Record} {bits : ℕ}

abbrev Holes (n : ℕ) := Fin n → Bool
def mixed (w : Tests n) (H : Holes n) (k : ℕ) : Sites (Fin n) → ℂ :=
  Sum.elim (fun j => spin ((w.left j).testBit k))
    (fun i => if H i then 0 else spin ((w.right i).testBit k))

theorem grid_mixed (t : Tests n) (H : Holes n) (k : ℕ) (j) : mixed t H k j ∈ grid := by
  cases j <;> simp only [mixed,Sum.elim_inl,Sum.elim_inr,spin] <;> split_ifs <;> simp [grid]

def zeros (H : Holes n) := (univ.filter fun i => H i).card

theorem weight_mixed (t : Tests n) (H : Holes n) (k : ℕ) :
    weight (mixed t H k) = zeros H := by
  have eq : (univ.filter fun j => mixed t H k j = 0) =
      (univ.filter fun j => H j).image (Sum.inr : Fin n → Sites (Fin n)) := by
    ext j
    cases j <;> simp [mixed,spin] <;> split_ifs <;> simp_all
  rw [Stripe.weight,eq,card_image_of_injective _ Sum.inr_injective]
  rfl

def holds (t : Tests n) (H : Holes n) (p : Fin n → Fin n) (k : ℕ) :=
  ∀ i, H i = false → (t.left (p i)).testBit k = (t.right i).testBit k

theorem at_right (t : Tests n) (H : Holes n) (k : ℕ) (P : Equiv.Perm (Fin n)) :
    eval (mixed t H k) (dimer P) =
        if holds t H P k then (2⁻¹:ℂ) ^ zeros H else 0 := by
  have aux (i) : eval (mixed t H k) (bond (P i) i) =
      if H i then 2⁻¹ else if (t.left (P i)).testBit k = (t.right i).testBit k then 1 else 0 := by
    cases a : H i <;> cases b : (t.left (P i)).testBit k <;> cases c : (t.right i).testBit k <;>
      norm_num [bond,mixed,spin,a,b,c]
  rw [dimer,map_prod]
  simp only [aux]
  split
  next ok =>
    rw [zeros,← prod_const,prod_filter]
    apply prod_congr rfl
    intro i _
    cases e : H i
    · simp [ok i e]
    rfl
  next bad =>
    unfold holds at bad
    push_neg at bad
    obtain ⟨i,e,h⟩ := bad
    exact prod_eq_zero (mem_univ i) (by simp [e,h])

def bitmap (t : Tests n) (H : Holes n) (p : Fin n → Fin n) :=
  agree t p ((List.finRange n).filter fun i => !(H i))

theorem bm_spec (t : Tests n) (H : Holes n) (p : Fin n → Fin n) (k : ℕ) :
    (bitmap t H p).testBit k = true ↔ k < t.width ∧ holds t H p k := by
  simp [bitmap,agree_spec,outcome,holds]

def live (t : Tests (n+1)) (H : Holes (n+1)) (bits : ℕ) (a b : Record) :=
  bitmap t H (row n bits a) &&& bitmap t H (row n bits b)

theorem test_pair {P Q : Drawing g.edge}
    (p : (P.val : Fin (n+1) → Fin (n+1)) = row n bits a)
    (q : (Q.val : Fin (n+1) → Fin (n+1)) = row n bits b)
    (H : Holes (n+1)) {k : ℕ} (hk : k < w.width) :
    eval (mixed w H k) (column (duo P Q)) =
      if (live w H bits a b).testBit k then ((2⁻¹:ℂ) ^ zeros H)^2 else 0 := by
  rw [←factor _ _ _ (show code P.val Q.val = (duo P Q).val from rfl),
    map_mul,at_right,at_right]
  simp only [live,Nat.testBit_and,Bool.and_eq_true,bm_spec,hk,true_and,p,q]
  split_ifs <;> simp_all [sq]

assert_kernel_only test_pair
assert_kernel_only weight_mixed
end
end TetraStereo.Clar.Packed
