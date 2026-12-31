import TetraStereo.Engine.RingDiolContacts
import TetraStereo.Engine.RingDiolTargets

/-!
# The unique two-distance solution for the cyclooctene diol

Fix the deposited heavy-atom frame and both C–H lengths. Ask for the
two ligand signs, allowing each H to range freely on its own sphere.
Candidates are distances to any heavy atom (including redundant bond
queries) and the distance between the two H atoms. Among all pairs, even
with repetitions, only H1A–C5 and H2A–O1 force both signs at the model
readings. One-sided tests already suffice for this pair.
-/

set_option autoImplicit false
namespace TetraStereo.Engine.RingDiolChoice

open RingDiolRelative RingDiolContacts RingDiolTargets
open TetraStereo.Combinatorics.HexagonStrip (V det)

inductive Probe where
  | atA (i : Fin 10)
  | atB (i : Fin 10)
  | betweenH
  deriving DecidableEq

open Probe

def idx (i : Fin 10) : Idx := ⟨i.val, by omega⟩

def Hit (x y : V) : Probe → Prop
  | atA i => ‖x - ref (idx i)‖ = ‖ref 12 - ref (idx i)‖
  | atB i => ‖y - ref (idx i)‖ = ‖ref 13 - ref (idx i)‖
  | betweenH => ‖x - y‖ = ‖ref 12 - ref 13‖

def Solves (a b : Probe) : Prop :=
  ∀ x y : V, ‖x - ref 0‖ = ‖ref 12 - ref 0‖ → ‖y - ref 1‖ = ‖ref 13 - ref 1‖ →
    Hit x y a → Hit x y b →
    det (ref 8 - x) (ref 1 - x) (ref 7 - x) < 0 ∧
    det (ref 9 - y) (ref 0 - y) (ref 2 - y) < 0

theorem swap {a b : Probe} (h : Solves a b) : Solves b a :=
  fun x y u v s t => h x y u v t s

theorem sufficient : Solves (atA 4) (atB 8) := by
  intro x y hx hy hx' hy'
  change ‖x - ref 4‖ = ‖ref 12 - ref 4‖ at hx'
  change ‖y - ref 8‖ = ‖ref 13 - ref 8‖ at hy'
  exact ⟨first_contact x hx.le (hx'.le.trans observed.1.le),
    second_contact y hy.le (observed.2.le.trans hy'.ge)⟩

/-- If a hydrogen lacks its own heavy probe, even an exact H–H distance
together with every probe on the opposite hydrogen cannot settle its sign. -/
theorem needs_A {a b : Probe} (h : Solves a b) :
    (∃ i, a = atA i) ∨ (∃ j, b = atA j) := by
  obtain ⟨x,hx,hh,pos⟩ := first_fails 13 (Or.inr rfl) (by decide)
  have hit (c : Probe) (miss : ¬∃ i, c = atA i) : Hit x (ref 13) c := by
    cases c with
    | atA i => exact (miss ⟨i,rfl⟩).elim
    | atB _ => rfl
    | betweenH => exact hh
  by_contra bad
  exact lt_asymm pos (h x (ref 13) hx rfl (hit a (fun e => bad (.inl e)))
    (hit b (fun e => bad (.inr e)))).1

theorem needs_B {a b : Probe} (h : Solves a b) :
    (∃ i, a = atB i) ∨ (∃ j, b = atB j) := by
  obtain ⟨y,hy,hh,pos⟩ := second_fails 12 (Or.inr rfl) (by decide)
  have hit (c : Probe) (miss : ¬∃ i, c = atB i) : Hit (ref 12) y c := by
    cases c with
    | atB i => exact (miss ⟨i,rfl⟩).elim
    | atA _ => rfl
    | betweenH =>
      change ‖ref 12 - y‖ = ‖ref 12 - ref 13‖
      rw [norm_sub_rev, norm_sub_rev (ref 12) (ref 13)]
      exact hh
  by_contra bad
  exact lt_asymm pos (h (ref 12) y rfl hy (hit a (fun e => bad (.inl e)))
    (hit b (fun e => bad (.inr e)))).2

theorem targets {i j : Fin 10} (h : Solves (atA i) (atB j)) : i = 4 ∧ j = 8 := by
  constructor
  · by_contra miss
    obtain ⟨x,hx,hi,pos⟩ := first_fails (idx i) (Or.inl i.isLt)
      (fun e => miss (Fin.ext (congrArg (@Fin.val 24) e)))
    exact lt_asymm pos (h x (ref 13) hx rfl hi rfl).1
  · by_contra miss
    obtain ⟨y,hy,hj,pos⟩ := second_fails (idx j) (Or.inl j.isLt)
      (fun e => miss (Fin.ext (congrArg (@Fin.val 24) e)))
    exact lt_asymm pos (h (ref 12) y rfl hy rfl hj).2

theorem unique_pair (a b : Probe) :
    Solves a b ↔ (a = atA 4 ∧ b = atB 8) ∨ (a = atB 8 ∧ b = atA 4) := by
  constructor
  · intro h
    have hb := needs_B h
    rcases needs_A h with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · rcases hb with ⟨j,e⟩ | ⟨j,rfl⟩
      · cases e
      obtain ⟨rfl,rfl⟩ := targets h
      exact Or.inl ⟨rfl,rfl⟩
    · rcases hb with ⟨j,rfl⟩ | ⟨j,e⟩
      · obtain ⟨rfl,rfl⟩ := targets (swap h)
        exact Or.inr ⟨rfl,rfl⟩
      cases e
  rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · exact sufficient
  · exact swap sufficient

theorem one_never (a : Probe) : ¬Solves a a := by
  rw [unique_pair]
  rintro (⟨rfl,e⟩|⟨rfl,e⟩) <;> cases e

assert_kernel_only swap
assert_kernel_only sufficient
assert_kernel_only needs_A
assert_kernel_only needs_B
assert_kernel_only targets
assert_kernel_only unique_pair
assert_kernel_only one_never

end TetraStereo.Engine.RingDiolChoice
