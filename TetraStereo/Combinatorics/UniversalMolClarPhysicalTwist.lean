import TetraStereo.Combinatorics.UniversalMolClarPhysicalEnvelope

/-! # Affine supports of the two-flip transition

A twisted support consists of physical words accepted by one
drawing and accepted by the other after the two-site flip.
Its translations are constant bit masks on the double drawing.
-/
namespace TetraStereo.Clar.Physical
open Finset Quantum Matching
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} {E : I → I → Prop} {P Q R S : Drawing E} {i j : Sites I} {x y : Bits I}

def moves (x y : Bits I) : Bits I := fun k => x k ^^ y k

def flat (P Q : Drawing E) (d : Bits I) := fits P.val d ∧ fits Q.val d

theorem moves_cancel (x y : Bits I) : moves x (moves x y) = y := by
  funext k
  simp [moves]

theorem flat_iff [Fintype I] (P Q : Drawing E) (d : Bits I) : flat P Q d ↔ Columns.entry (duo P Q) d = 1 := by
  rw [←Columns.corner,←Columns.factor P.val Q.val _ rfl,map_mul,eval_dimer,eval_dimer]
  unfold flat
  split_ifs <;> simp_all

theorem accepts_moves (p : Star.accepts P.val x) :
    Star.accepts P.val y ↔ fits P.val (moves x y) := by
  refine forall_congr' fun k => ?_
  change y (.inl (P.val k)) = !(y (.inr k)) ↔
    (x (.inl (P.val k)) ^^ y (.inl (P.val k))) = (x (.inr k) ^^ y (.inr k))
  rw [p.at_site]
  cases x (.inr k) <;> cases y (.inl (P.val k)) <;> cases y (.inr k) <;> decide

variable [DecidableEq I]

def Twist (P Q : Drawing E) (i j : Sites I) (x : Bits I) :=
  Star.accepts P.val x ∧ Star.accepts Q.val (turn i j x)

theorem moves_turn (i j : Sites I) (x y : Bits I) :
    moves (turn i j x) (turn i j y) = moves x y := by
  funext k
  simp only [turn,moves]
  split <;> cases x k <;> cases y k <;> rfl

theorem Twist.moves_iff (p : Twist P Q i j x) : Twist P Q i j y ↔ flat P Q (moves x y) := by
  rw [Twist,accepts_moves p.1,accepts_moves p.2,moves_turn]
  rfl

theorem turn_twist (P Q : Drawing E) (i j : Sites I) (x : Bits I) :
    Twist P Q i j (turn i j x) ↔ Twist Q P i j x := by rw [Twist,turn_twice,and_comm];rfl

theorem twist_iff (P Q : Drawing E) (i j : Sites I) :
    (∃ x, Twist P Q i j x) ↔ Star.Connected P.val Q.val (xx i j) := by
  simp only [Twist,Star.Connected,xx_flip]

variable [Fintype I]

omit [DecidableEq I] in
theorem collision.flat_eq (f : collision P Q R S) (d : Bits I) : flat P Q d ↔ flat R S d := by
  rw [flat_iff,flat_iff,f]

theorem collision.touches (f : collision P Q R S) (p : Twist P Q i j x) :
    ∃ y, Twist R S i j y :=
  (twist_iff ..).mpr ((f.connected _).mp ((twist_iff ..).mp ⟨x,p⟩))

theorem Twist.opposite (p : Twist P Q i j x) (h : i ≠ j) : x i ≠ x j := by
  have b (U : Drawing E) : Balanced (Bonds.bond U.val) := by
    intro a k
    exact Star.bond_off fun g => k (Support.admissible_iff.mpr ⟨U,g⟩).balanced
  exact balanced_turn (b P) (b Q) h (Star.bond_ne p.1) (Star.bond_ne p.2)

theorem Twist.identify (p : Twist P Q i j x) (q : Twist R S i j y)
    (h : i ≠ j) (e : fixed i j x y) : x = y ∨ turn i j x = y := by
  have t : ∀ a b : Bool, a ≠ b → b = !a := by decide +kernel
  by_cases a : x i = y i
  · left
    have b := p.opposite h
    have c := q.opposite h
    have d : x j = y j := by rw [t _ _ b,t _ _ c,a]
    rw [←put_recover h e,←a,←d,put_labels h]
  right
  have b := p.opposite h
  have c := q.opposite h
  have u : y i = !(x i) := t _ _ a
  have v : y j = !(x j) := by rw [t _ _ b,t _ _ c,u]
  rw [←put_recover h e,u,v,put_turn h]

assert_kernel_only Twist.moves_iff
assert_kernel_only collision.touches
assert_kernel_only Twist.opposite
assert_kernel_only Twist.identify
end
end TetraStereo.Clar.Physical
