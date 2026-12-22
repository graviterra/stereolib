import TetraStereo.Replication.AuxiliaryTest
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
The auxiliary points are tangent vectors to a paraboloid. At integer
levels the last coordinate of the normal has only linearly many values.
-/
noncomputable section
namespace Replication.Auxiliary
open Finset

abbrev Ambient (k : ℕ) := Point (Option (Fin k))
abbrev Cell (k m : ℕ) := Fin k → Fin m
variable {k m : ℕ}

def level (a : Cell k m) (i : Fin k) : ℕ := 2 * (a i).val + 1

def query (u : Fin k → ℕ) (b : ℕ) : Option (Fin k) → ℝ
  | none => -(∑ i, (u i : ℝ)) - b
  | some i => Real.sqrt (u i)

def tangent (a : Cell k m) : Ambient k :=
  (fun j => j.elim (-1) (fun i => -2 * Real.sqrt (level a i)),
    ∑ i, (level a i : ℝ))

def realizes (B : Finset (Cell k m)) (Q : Set (Ambient k)) : Prop :=
  ∀ u : Fin k → ℕ, (∀ i, u i < 2 * m) → ∀ b : ℕ, b ≤ 1 →
    (detected (query u b) Q ↔ b = 0 ∧ ∃ a ∈ B, u = level a)

theorem tangent_value (a : Cell k m) (u : Fin k → ℕ) (b : ℕ) :
    value (query u b) (tangent a) =
      b + ∑ i, (Real.sqrt (u i) - Real.sqrt (level a i)) ^ 2 := by
  have term (i : Fin k) :
      (Real.sqrt (u i) - Real.sqrt (level a i)) ^ 2 =
       (u i : ℝ) + (level a i : ℝ) + Real.sqrt (u i) * (-2 * Real.sqrt (level a i)) := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (u i)),
      Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (level a i))]
  simp only [value, Fintype.sum_option, query, tangent, Option.elim, term, sum_add_distrib]
  ring

theorem tangent_detects (a : Cell k m) (u : Fin k → ℕ) (b : ℕ) :
    value (query u b) (tangent a) ≤ 0 ↔ b = 0 ∧ u = level a := by
  rw [tangent_value]
  constructor
  · intro h
    have hn : 0 ≤ ∑ i, (Real.sqrt (u i) - Real.sqrt (level a i)) ^ 2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    have hb := Nat.cast_nonneg (α := ℝ) b
    have hz : (b : ℝ) = 0 := by linarith
    refine ⟨Nat.cast_eq_zero.mp hz, ?_⟩
    funext i
    have hi : (Real.sqrt (u i) - Real.sqrt (level a i)) ^ 2 ≤
        ∑ j, (Real.sqrt (u j) - Real.sqrt (level a j)) ^ 2 :=
      single_le_sum (f := fun j => (Real.sqrt (u j) - Real.sqrt (level a j)) ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ i)
    have eq : Real.sqrt (u i) = Real.sqrt (level a i) := by nlinarith
    have e := congrArg (fun x : ℝ => x ^ 2) eq
    dsimp at e
    rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)] at e
    exact Nat.cast_injective e
  · rintro ⟨rfl, rfl⟩
    simp

/-- All subsets of the grid have a realization on the same labelled panels. -/
theorem tangent_realizes (B : Finset (Cell k m)) :
    realizes B (tangent '' (B : Set (Cell k m))) := by
  intro u _ b _
  rw [detected_iff]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hv⟩
    obtain ⟨hb, hu⟩ := (tangent_detects a u b).mp hv
    exact ⟨hb, a, ha, hu⟩
  · rintro ⟨hb, a, ha, hu⟩
    exact ⟨tangent a, ⟨a, ha, rfl⟩, (tangent_detects a u b).mpr ⟨hb, hu⟩⟩

theorem shifted (q : Ambient k) (u : Fin k → ℕ) :
    value (query u 1) q = value (query u 0) q - q.1 none := by
  simp only [value, Fintype.sum_option, query, Nat.cast_one, Nat.cast_zero]
  ring

theorem changed (q : Ambient k) (u : Fin k → ℕ) (i : Fin k) (j : ℕ) :
    value (query (Function.update u i j) 0) q - value (query u 0) q =
    (Real.sqrt j - Real.sqrt (u i)) *
      (q.1 (some i) - q.1 none * (Real.sqrt j + Real.sqrt (u i))) := by
  have diff (f : Fin k → ℕ → ℝ) :
      (∑ t, f t (Function.update u i j t)) - (∑ t, f t (u t)) = f i j - f i (u i) := by
    rw [← sum_sub_distrib, sum_eq_single i]
    · rw [Function.update_self]
    · intro t _ h
      simp [Function.update_of_ne h]
    · simp
  have h1 := diff (fun _ n => (n : ℝ))
  have h2 := diff (fun t n => Real.sqrt n * q.1 (some t))
  simp only [value, Fintype.sum_option, query, Nat.cast_zero]
  rw [sub_eq_iff_eq_add.mp h1, sub_eq_iff_eq_add.mp h2]
  have h3 := congrArg (fun t : ℝ => t * q.1 none)
    (Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) j))
  have h4 := congrArg (fun t : ℝ => t * q.1 none)
    (Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (u i)))
  dsimp at h3 h4
  linarith

private theorem bounded_level (a : Cell k m) (i : Fin k) : level a i < 2*m := by
  unfold level
  omega

private theorem intermediate {B : Finset (Cell k m)} {Q : Set (Ambient k)}
    (h : realizes B Q) {q : Ambient k} (hq : q ∈ Q)
    (a : Cell k m) (i : Fin k) {j : ℕ} (hj : j < 2*m) (he : ∃ r, j = 2*r) :
    0 < value (query (Function.update (level a) i j) 0) q := by
  have hb : ∀ t, Function.update (level a) i j t < 2*m := by
    intro t
    by_cases ht : t = i
    · rw [ht, Function.update_self]; exact hj
    · rw [Function.update_of_ne ht]
      exact bounded_level a t
  by_contra! hn
  have hp := (detected_iff _ Q).mpr ⟨q, hq, hn⟩
  obtain ⟨_, c, _, hc⟩ := (h _ hb 0 (by decide)).mp hp
  have hci := congrFun hc i
  rw [Function.update_self] at hci
  obtain ⟨r, hr⟩ := he
  unfold level at hci
  omega

private theorem incompatible {B : Finset (Cell k m)} {Q : Set (Ambient k)}
    (h : realizes B Q) {q : Ambient k} (hq : q ∈ Q) (a c : Cell k m) (i : Fin k)
    (hac : level a i < level c i)
    (ha : value (query (level a) 0) q ≤ 0) (hc : value (query (level c) 0) q ≤ 0) :
    False := by
  have hn : q.1 none < 0 := by
    by_contra! hn
    have hs : value (query (level a) 1) q ≤ 0 := by rw [shifted]; linarith
    have hp := (detected_iff _ Q).mpr ⟨q, hq, hs⟩
    exact one_ne_zero ((h _ (bounded_level a) 1 le_rfl).mp hp).1
  let j := level a i + 1
  have ha' : level a i < j := Nat.lt_succ_self _
  have hc' : j < level c i := by
    unfold j level
    unfold level at hac
    omega
  have hj := hc'.trans (bounded_level c i)
  have he : ∃ r, j = 2*r := by
    refine ⟨(a i).val + 1, ?_⟩
    unfold j level
    omega
  have grow (x : Cell k m) (hx : value (query (level x) 0) q ≤ 0) :
      0 < (Real.sqrt j - Real.sqrt (level x i)) *
        (q.1 (some i) - q.1 none * (Real.sqrt j + Real.sqrt (level x i))) := by
    rw [← changed]
    exact sub_pos.mpr (hx.trans_lt (intermediate h hq x i hj he))
  have l1 := Real.sqrt_lt_sqrt (Nat.cast_nonneg (α := ℝ) (level a i))
    (Nat.cast_lt.mpr ha')
  have l2 := Real.sqrt_lt_sqrt (Nat.cast_nonneg (α := ℝ) j)
    (Nat.cast_lt.mpr hc')
  have pa := pos_of_mul_pos_right (grow a ha) (sub_pos.mpr l1).le
  have pc := neg_of_mul_pos_right (grow c hc) (sub_neg.mpr l2).le
  nlinarith

/-- Each auxiliary can witness at most one positive cell. -/
theorem witness_unique {B : Finset (Cell k m)} {Q : Set (Ambient k)}
    (h : realizes B Q) {q : Ambient k} (hq : q ∈ Q) (a c : Cell k m)
    (ha : value (query (level a) 0) q ≤ 0) (hc : value (query (level c) 0) q ≤ 0) :
    a = c := by
  funext i
  rcases lt_trichotomy (level a i) (level c i) with lt | eq | gt
  · exact (incompatible h hq a c i lt ha hc).elim
  · unfold level at eq
    exact Fin.ext (by omega)
  · exact (incompatible h hq c a i gt hc ha).elim

theorem cost_lower {B : Finset (Cell k m)} {Q : Finset (Ambient k)}
    (h : realizes B Q) : B.card ≤ Q.card := by
  have get (a : B) : ∃ q : Q, value (query (level a.val) 0) q.val ≤ 0 := by
    have hp := (h _ (bounded_level a.val) 0 (by decide)).mpr ⟨rfl, a.val, a.property, rfl⟩
    obtain ⟨q, hq, hv⟩ := (detected_iff _ _).mp hp
    exact ⟨⟨q, hq⟩, hv⟩
  choose w hw using get
  have hin : Function.Injective w := by
    intro a c eq
    have he := hw a
    rw [eq] at he
    exact Subtype.ext (witness_unique h (w c).property _ _ he (hw c))
  simpa using Fintype.card_le_of_injective w hin

#print axioms tangent_realizes
#print axioms witness_unique
#print axioms cost_lower

end Replication.Auxiliary
