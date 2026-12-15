import TetraStereo.Combinatorics.UniversalContactSafeMeter

/-!
# Canonical tip indices and Cartesian separation checks

The coordinates of the three anchors are separated from each other
and from every tip by the positive distances in a validated fan.
Testing the remaining tip pairs suffices. This direct implementation
visits every ordered pair, including the diagonal.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan

open HexagonStrip HexagonCage.Runtime

private def fillIndicesM (n k : ℕ) : (m : ℕ) → k + m = n → Meter (List (Fin n))
  | 0,_ => unitOp []
  | m+1,h => (fillIndicesM n (k+1) m (by omega)).localOp ((⟨k,by omega⟩ : Fin n)::·)

private theorem fillIndicesM_spec (n k m : ℕ) (h : k + m = n) :
    (fillIndicesM n k m h).out.map Fin.val = List.range' k m ∧
    (fillIndicesM n k m h).steps = m+1 := by
  induction m generalizing k with
  | zero => exact ⟨rfl,rfl⟩
  | succ m ih =>
    obtain ⟨out,steps⟩ := ih (k+1) (by omega)
    simp only [fillIndicesM,Meter.localOp,List.map_cons,List.range',out,steps,and_self]

def tipIndicesM (n : ℕ) := fillIndicesM n 0 n (Nat.zero_add n)

theorem tipIndicesM_out (n : ℕ) : (tipIndicesM n).out = List.finRange n := by
  apply List.map_injective_iff.mpr (Fin.val_injective (n := n))
  rw [tipIndicesM,(fillIndicesM_spec _ _ _ _).1,List.map_coe_finRange_eq_range,List.range_eq_range']

theorem tipIndicesM_steps (n : ℕ) : (tipIndicesM n).steps = n+1 :=
  (fillIndicesM_spec n 0 n (Nat.zero_add n)).2

private def sameVecM (u v : QVec) : Meter Bool :=
  let c := fun x => unitOp (decide (u x = v x))
  (c 0).and ((c 1).and (c 2))

private theorem sameVecM_iff (u v : QVec) : (sameVecM u v).out = true ↔ u = v := by
  simp only [sameVecM,Meter.and,Meter.both,unitOp,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨a,b,c⟩
    funext x
    fin_cases x <;> first | exact a | exact b | exact c
  rintro rfl
  exact ⟨rfl,rfl,rfl⟩

variable {J : Type} [DecidableEq J]

def tipsApartM (xs : List J) (p : QSites J) : Meter Bool :=
  forAll xs fun x => forAll xs fun y =>
    (unitOp (decide (x = y))).or ((sameVecM (p (.inr x)) (p (.inr y))).localOp Bool.not)

theorem tipsApartM_steps (xs : List J) (p : QSites J) :
    (tipsApartM xs p).steps = xs.length*(9*xs.length+2)+1 := by
  simp only [tipsApartM,forAll,sameVecM,Meter.or,Meter.and,Meter.localOp,Meter.both,unitOp,
    cells_const,loop]
  ring

omit [DecidableEq J] in
private theorem realSites_eq (p : QSites J) (x y : Fin 3 ⊕ J) :
    realSites p x = realSites p y ↔ p x = p y := by
  constructor
  · intro eq
    funext k
    have same : (p x k : ℝ) = p y k := congrArg (fun u : V => u k) eq
    exact Rat.cast_injective same
  intro eq
  unfold realSites
  rw [eq]

theorem tipsApartM_iff {E : Type} {xs : List J} {p : QSites J} {D : Data J E}
    (h : D.Listed) (v : D.Valid) (full : ∀ x, x ∈ xs) (m : realSites p ∈ D.region) :
    (tipsApartM xs p).out = true ↔ Function.Injective (realSites p) := by
  letI := h.inhabited
  simp only [tipsApartM,forAll,List.all_eq_true,Meter.or,Meter.both,Meter.localOp,unitOp,
    Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true',Bool.eq_false_iff,
    full,forall_const]
  constructor
  · intro pass
    apply (m.1.injective_iff v.pos v.hK).mpr
    intro x y ne _ eq
    exact ((pass x y).resolve_left ne) ((sameVecM_iff _ _).mpr ((realSites_eq p _ _).mp eq))
  intro ip x y
  exact or_iff_not_imp_left.mpr fun ne eq =>
    ne (Sum.inr.inj (ip ((realSites_eq p _ _).mpr ((sameVecM_iff _ _).mp eq))))

assert_kernel_only tipIndicesM_out
assert_kernel_only tipIndicesM_steps
assert_kernel_only tipsApartM_steps
assert_kernel_only tipsApartM_iff

end TetraStereo.Combinatorics.Universal.Flip.Fan
