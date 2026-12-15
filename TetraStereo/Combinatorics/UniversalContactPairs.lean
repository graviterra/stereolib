import TetraStereo.Combinatorics.UniversalContactFixed

/-!
# Generating the additional pairs for distinct labeled sites

A Cartesian product over supplied tip indices is generated once.
Each ordered pair gets one binary test, vacuous unless distinct tips
have the same parameter. Keeping the diagonal and both orders gives a
simple input-independent cost and supports repeated indices.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan.Data
open HexagonCage.Runtime

variable {J E : Type}

private def prependM (x : J) (z : List (E ⊕ J × J)) :
    List J → Meter (List (E ⊕ J × J))
  | [] => unitOp z
  | y::ys => (prependM x z ys).next fun tail =>
      (unitOp (x,y)).localOp fun p => .inr p :: tail

private def crossM (xs : List J) (z : List (E ⊕ J × J)) :
    List J → Meter (List (E ⊕ J × J))
  | [] => unitOp z
  | x::ys => (crossM xs z ys).next fun tail => prependM x tail xs

private theorem prependM_spec (x : J) (z : List (E ⊕ J × J)) (xs : List J) :
    (prependM x z xs).steps = 3*xs.length+1 ∧
    (prependM x z xs).out = xs.map (fun y => Sum.inr (x,y)) ++ z := by
  induction xs with
  | nil => simp [prependM,unitOp]
  | cons _ _ ih =>
    simp only [prependM,Meter.next,unitOp,Meter.localOp,ih.1,ih.2,
      List.map_cons,List.cons_append,List.length_cons]
    exact ⟨by omega,trivial⟩

private theorem crossM_spec (xs : List J) (z : List (E ⊕ J × J)) (ys : List J) :
    (crossM xs z ys).steps = ys.length*(3*xs.length+2)+1 ∧
    (crossM xs z ys).out = (ys ×ˢ xs).map Sum.inr ++ z := by
  induction ys with
  | nil => simp [crossM,unitOp]
  | cons _ _ ih =>
    simp only [crossM,Meter.next,ih.1,ih.2,(prependM_spec _ _ _).1,
      (prependM_spec _ _ _).2,List.length_cons,List.product_cons,List.map_append,
      List.map_map,Function.comp_def,List.append_assoc]
    exact ⟨by ring,trivial⟩

variable (D : Data J E)

def pairsM :=
  (emit D.es fun e => unitOp (Sum.inl e : E ⊕ J × J)).next fun z => crossM D.xs z D.xs

theorem pairsM_out :
    D.pairsM.out = (D.xs ×ˢ D.xs).map Sum.inr ++ D.es.map Sum.inl := by
  simp only [pairsM,Meter.next,emit,unitOp,(crossM_spec _ _ _).2]

theorem pairsM_steps :
    D.pairsM.steps = D.xs.length*(3*D.xs.length+2) + 2*D.es.length + 3 := by
  simp only [pairsM,Meter.next,emit,unitOp,(crossM_spec _ _ _).1,cells_const,loop]
  ring

def leftLabel := Sum.elim D.i (Prod.fst : J × J → J)
def rightLabel := Sum.elim D.j (Prod.snd : J × J → J)

variable [DecidableEq J]

def pairM (s u : ℚ) (e : E ⊕ J × J) (P : Bool) : Meter Bool :=
  match e with
  | .inl a => (D.edgeM u a P).localOp id
  | .inr (x,y) =>
    let skip := (unitOp (decide (x = y))).or (unitOp (decide (D.k x ≠ D.k y)))
    let sep := ((unitOp (4-D.k x)).localOp fun r => decide (s < r)).and (unitOp (!P))
    (skip.or sep).localOp id

theorem pairM_cost (s u : ℚ) (e : E) (x y : J) (P : Bool) :
    (D.pairM s u (.inl e) P).steps = 32 ∧
    (D.pairM s u (.inr (x,y)) P).steps = 9 := ⟨rfl,rfl⟩

theorem pairM_test (s u : ℚ) (x y : J) (P : Bool) :
    (D.pairM s u (.inr (x,y)) P).out = true ↔
      (x ≠ y → D.K x = D.K y → (s:ℝ) < 4-D.K x ∧ P ≠ true) := by
  have e : (s:ℝ) < 4-D.K x ↔ s < 4-D.k x := by
    unfold K
    exact_mod_cast (Iff.rfl : s < 4-D.k x ↔ s < 4-D.k x)
  rw [e]
  simp only [pairM,Meter.or,Meter.and,Meter.both,Meter.localOp,unitOp,
    Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,K,
    Rat.cast_inj,id_eq,ne_eq]
  cases P <;> simp <;> tauto

assert_kernel_only pairsM_steps
assert_kernel_only pairsM_out
assert_kernel_only pairM_test
end TetraStereo.Combinatorics.Universal.Flip.Fan.Data
