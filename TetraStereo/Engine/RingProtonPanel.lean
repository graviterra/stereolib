import TetraStereo.Engine.RingProtonContacts
import TetraStereo.Engine.RingDiolChoice

/-!
# Which static proton distances force both diol readings?

Only H1A and H2A move. A stationary target is a point in the deposited
frame. The distance between the two moving sites is a separate query.
At these readings even the mutual distance plus all stationary-target
queries on one side leave a strict reversal possible on the other.
Consequently a successful pair must contain a stationary target for
each moving site. The two independent circle tests are then exact.

These are constraints on one placement, without dynamical averaging.
-/

set_option autoImplicit false
namespace TetraStereo.Engine.RingProtonPanel

open RingDiolRelative RingProtonContacts RingDiolTargets
open TetraStereo.Combinatorics.HexagonStrip (V det)

inductive Probe where
  | atA (i : Idx)
  | atB (i : Idx)
  | betweenH
  deriving DecidableEq

open Probe

def Hit (x y : V) : Probe → Prop
  | atA i => ‖x - ref i‖ = ‖ref 12 - ref i‖
  | atB i => ‖y - ref i‖ = ‖ref 13 - ref i‖
  | betweenH => ‖x - y‖ = ‖ref 12 - ref 13‖

def Solves (a b : Probe) : Prop :=
  ∀ x y : V, ‖x - ref 0‖ = ‖ref 12 - ref 0‖ → ‖y - ref 1‖ = ‖ref 13 - ref 1‖ →
    Hit x y a → Hit x y b →
    det (ref 8 - x) (ref 1 - x) (ref 7 - x) < 0 ∧
    det (ref 9 - y) (ref 0 - y) (ref 2 - y) < 0

theorem swap {a b : Probe} (h : Solves a b) : Solves b a :=
  fun x y u v s t => h x y u v t s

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

theorem cross_iff (i j : Idx) :
    Solves (atA i) (atB j) ↔ flag 0 first i = true ∧ flag 1 second j = true := by
  rw [flag_iff, flag_iff]
  constructor
  · intro h
    exact ⟨fun x b t => (h x (ref 13) b rfl t rfl).1,
      fun y b t => (h (ref 12) y rfl b rfl t).2⟩
  rintro ⟨u,v⟩ x y bx by' tx ty
  exact ⟨u x bx tx, v y by' ty⟩

theorem one_never (a : Probe) : ¬ Solves a a := by
  intro h
  have ha := or_self_iff.mp (needs_A h)
  have hb := or_self_iff.mp (needs_B h)
  obtain ⟨_, rfl⟩ := ha
  obtain ⟨_, e⟩ := hb
  cases e

def candidates (u v : List Idx) : List Probe :=
  u.map atA ++ v.map atB ++ [betweenH]

def pairs : List Probe → List (Probe × Probe)
  | [] => []
  | a :: tail => tail.map (fun b => (a,b)) ++ pairs tail

theorem pairs_iff {a b : Probe} {xs : List Probe} (nd : xs.Nodup) :
    ((a,b) ∈ pairs xs ∨ (b,a) ∈ pairs xs) ↔ a ∈ xs ∧ b ∈ xs ∧ a ≠ b := by
  induction xs with
  | nil => simp [pairs]
  | cons p xs ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    have step (u v : Probe) :
        (u,v) ∈ pairs (p :: xs) ↔ (u = p ∧ v ∈ xs) ∨ (u,v) ∈ pairs xs := by
      simp [pairs, eq_comm, and_comm]
    rw [step, step, List.mem_cons, List.mem_cons]
    have e := ih tail
    grind

/-- Precompute the passing targets once per side. -/
def wins (l r : List Idx) : Probe × Probe → Bool
  | (atA i,atB j) => decide (i ∈ l ∧ j ∈ r)
  | (atB j,atA i) => decide (i ∈ l ∧ j ∈ r)
  | _ => false

def winners (u v : List Idx) :=
  (pairs (candidates u v)).filter (wins (u.filter (flag 0 first)) (v.filter (flag 1 second)))

theorem correct {a b : Probe} {u v : List Idx}
    (ha : a ∈ candidates u v) (hb : b ∈ candidates u v) :
    wins (u.filter (flag 0 first)) (v.filter (flag 1 second)) (a,b) = true ↔
      Solves a b := by
  have eq (i j : Idx) (hi : atA i ∈ candidates u v) (hj : atB j ∈ candidates u v) :
      (i ∈ u.filter (flag 0 first) ∧ j ∈ v.filter (flag 1 second)) ↔
        Solves (atA i) (atB j) := by
    have x : i ∈ u := by simpa [candidates] using hi
    have y : j ∈ v := by simpa [candidates] using hj
    simp only [List.mem_filter, x, y, true_and, cross_iff]
  constructor
  · intro h
    cases a <;> cases b <;> simp only [wins, decide_eq_true_eq, Bool.false_eq_true] at h
    · exact (eq _ _ ha hb).mp h
    · exact swap ((eq _ _ hb ha).mp h)
  intro h
  have t := needs_B h
  rcases needs_A h with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rcases t with ⟨j,e⟩ | ⟨j,rfl⟩
    · cases e
    exact decide_eq_true ((eq _ _ ha hb).mpr h)
  · rcases t with ⟨j,rfl⟩ | ⟨j,e⟩
    · exact decide_eq_true ((eq _ _ hb ha).mpr (swap h))
    cases e

theorem complete {u v : List Idx} (nd : (candidates u v).Nodup) (a b : Probe) :
    ((a,b) ∈ winners u v ∨ (b,a) ∈ winners u v) ↔
    a ∈ candidates u v ∧ b ∈ candidates u v ∧ Solves a b := by
  rw [winners, List.mem_filter, List.mem_filter]
  constructor
  · rintro (⟨p,h⟩ | ⟨p,h⟩)
    · obtain ⟨ha,hb,_⟩ := (pairs_iff nd).mp (Or.inl p)
      exact ⟨ha,hb,(correct ha hb).mp h⟩
    · obtain ⟨hb,ha,_⟩ := (pairs_iff nd).mp (Or.inl p)
      exact ⟨ha,hb,swap ((correct hb ha).mp h)⟩
  rintro ⟨ha,hb,h⟩
  have ne : a ≠ b := by rintro rfl; exact one_never a h
  rcases (pairs_iff nd).mpr ⟨ha,hb,ne⟩ with p | p
  · exact Or.inl ⟨p,(correct ha hb).mpr h⟩
  · exact Or.inr ⟨p,(correct hb ha).mpr (swap h)⟩

def Counts (u v : List Idx) (n m k : Nat) : Prop :=
  (candidates u v).Nodup ∧ (candidates u v).length = n ∧
  (pairs (candidates u v)).length = m ∧ (winners u v).length = k

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem proton_targets (i : Idx) :
    i ∈ targets ↔ 10 ≤ i.val ∧ i ≠ 12 ∧ i ≠ 13 := by
  revert i
  decide +kernel

theorem protons : Counts targets targets 25 300 16 := by
  unfold Counts winners
  rw [screen.1, screen.2.1]
  decide +kernel

theorem combined : Counts (heavyA ++ targets) (heavyB ++ targets) 43 903 25 := by
  unfold Counts winners
  rw [List.filter_append, List.filter_append, screen.1, screen.2.1,
    screen.2.2.1, screen.2.2.2]
  decide +kernel

/-- H1A–H5A and H2A–H6A settle the two signs for one static placement. -/
theorem vinyl : Solves (atA 18) (atB 19) := by
  rw [cross_iff]
  decide +kernel

assert_kernel_only swap
assert_kernel_only needs_A
assert_kernel_only needs_B
assert_kernel_only cross_iff
assert_kernel_only one_never
assert_kernel_only pairs_iff
assert_kernel_only correct
assert_kernel_only complete
assert_kernel_only proton_targets
assert_kernel_only protons
assert_kernel_only combined
assert_kernel_only vinyl

end TetraStereo.Engine.RingProtonPanel
