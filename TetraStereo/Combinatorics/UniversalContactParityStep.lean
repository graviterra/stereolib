import TetraStereo.Combinatorics.UniversalContactParityTable

/-!
# Exact solution sets after one parity edge

If the edge forces opposite endpoint bits, their XOR must be true.
If it forces equal bits, their XOR must be false. The required XOR
of their representative bits also accounts for the two row offsets.
The update preserves precisely the old assignments satisfying the edge.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan.Parity

open HexagonCage.Runtime

variable {J : Type} [DecidableEq J]

def stepM (t : Rows J) (i j : J) (same diff : Bool) : Meter (Bool × Rows J) :=
  (readM i t).next fun x =>
  (readM j t).next fun y =>
  ((unitOp (x.2 ^^ y.2)).localOp (· ^^ diff)).next fun f =>
  (unitOp (same && diff)).next fun free =>
    let compatible := ((unitOp (decide (x.1 ≠ y.1))).or (unitOp (!f))).localOp (· || free)
    let ok := (unitOp (same || diff)).and compatible
    let table := (editM x.1 y.1 f t).localOp fun w => if free then t else w
    ok.both table Prod.mk

theorem stepM_steps (t : Rows J) (i j : J) (same diff : Bool) :
    (stepM t i j same diff).steps = 10*t.length+18 := by
  simp only [stepM,Meter.next,Meter.localOp,Meter.both,Meter.or,Meter.and,
    unitOp,readM_steps,editM_steps]
  omega

theorem stepM_length (t : Rows J) (i j : J) (same diff : Bool) :
    (stepM t i j same diff).out.2.length = t.length := by
  simp only [stepM,Meter.next,Meter.localOp,Meter.both,unitOp]
  split
  · rfl
  exact editM_length _ _ _ _

theorem stepM_covers {t : Rows J} (cov : Covers t) (i j : J) (same diff : Bool) :
    Covers (stepM t i j same diff).out.2 := by
  simp only [stepM,Meter.next,Meter.localOp,Meter.both,unitOp]
  split
  · exact cov
  exact editM_covers _ _ _ cov

private theorem translate (x y a b d : Bool) :
    ((x ^^ a) ^^ (y ^^ b)) = d ↔ x = (y ^^ ((a ^^ b) ^^ d)) := by
  decide +revert

private theorem flags (x y s d : Bool) :
    (if x == y then s else d) = true ↔
      (s || d) = true ∧ ((s && d) = true ∨ (x ^^ y) = d) := by
  decide +revert

private theorem equation {t : Rows J} (cov : Covers t) (x y : J × Bool) (d : Bool)
    (R : (J → Bool) → Prop) :
    let f := (x.2 ^^ y.2) ^^ d
    (x.1 ≠ y.1 ∨ f = false) ∧ (∃ g, R (paint (editM x.1 y.1 f t).out g)) ↔
      ∃ g, (value g x ^^ value g y) = d ∧ R (paint t g) := by
  let f := (x.2 ^^ y.2) ^^ d
  simp only [value,translate]
  constructor
  · rintro ⟨ok,g,h⟩
    rw [edit_paint _ _ _ _ cov] at h
    refine ⟨redirect x.1 y.1 f g,?_,h⟩
    rcases ok with ne|e
    · simp [redirect,Ne.symm ne,f]
    change f = false at e
    change redirect x.1 y.1 f g x.1 = (redirect x.1 y.1 f g y.1 ^^ f)
    simp [e,redirect]
  rintro ⟨g,h,rest⟩
  change g x.1 = (g y.1 ^^ f) at h
  have fixed : redirect x.1 y.1 f g = g := by
    funext z
    unfold redirect
    split
    · next he => rw [he,h]
    rfl
  refine ⟨?_,g,?_⟩
  · by_cases eq : x.1 = y.1
    · right
      rw [eq] at h
      change f = false
      cases hv : g y.1 <;> cases hf : f <;> simp_all
    exact Or.inl eq
  rw [edit_paint _ _ _ _ cov,fixed]
  exact rest

theorem stepM_iff {t : Rows J} (cov : Covers t) (i j : J) (same diff : Bool)
    (R : (J → Bool) → Prop) :
    (stepM t i j same diff).out.1 = true ∧
      (∃ g, R (paint (stepM t i j same diff).out.2 g)) ↔
    ∃ g, (if paint t g i == paint t g j then same else diff) = true ∧ R (paint t g) := by
  simp only [stepM,Meter.next,Meter.localOp,Meter.both,Meter.or,Meter.and,
    unitOp,flags,paint]
  rw [Bool.and_eq_true]
  simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq]
  cases free : (same && diff) with
  | true =>
    simp only [ite_true,or_true,true_or,and_true]
    exact exists_and_left.symm
  | false =>
    simp only [Bool.false_eq_true,ite_false,or_false,false_or,and_assoc]
    have e := equation cov (readM i t).out (readM j t).out diff R
    dsimp only at e
    rw [e]
    exact exists_and_left.symm

assert_kernel_only stepM_iff
assert_kernel_only stepM_steps

end TetraStereo.Combinatorics.Universal.Flip.Fan.Parity
