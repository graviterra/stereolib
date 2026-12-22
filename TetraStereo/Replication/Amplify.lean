import TetraStereo.Replication.Basis
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Anti-exchange from independent tests

Use nonnegative multiplicative scores. Exponentiation identifies these
with additive log-scores allowing impossible outcomes (score zero here).
An experiment observes the maximum over its alternatives. On an empty
family the predicate below returns false, recording nonemptiness.
-/
namespace Replication
open Finset

variable {X W : Type*}

def Hidden (s : W → X → ℝ) (A : Finset X) (x : X) : Prop :=
  ∀ t, ∃ a ∈ A, s t x ≤ s t a

def Realizes (s : W → X → ℝ) (c : ClosureOperator (Finset X)) : Prop :=
  ∀ A x, x ∈ c A ↔ Hidden s A x

structure Experiment (s : W → X → ℝ) : Prop where
  available : Nonempty W
  nonneg : ∀ t x, 0 ≤ s t x
  product : ∀ t u, ∃ w, ∀ x, s w x = s t x * s u x
  distinguishes : ∀ x y, (∀ t, s t x = s t y) → x = y

variable {s : W → X → ℝ}

lemma repeat_probe (exp : Experiment s) (t u : W) (n : ℕ) :
    ∃ w, ∀ x, s w x = s t x ^ n * s u x := by
  induction n with
  | zero => exact ⟨u, fun x => by simp⟩
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih
    obtain ⟨v, hv⟩ := exp.product t w
    exact ⟨v, fun x => by rw [hv, hw, pow_succ', mul_assoc]⟩

lemma amplify {a b r d : ℝ} (ha : 0 ≤ a) (hab : a < b) (hr : 0 ≤ r) (hd : 0 < d) :
    ∃ n : ℕ, a ^ n * r < b ^ n * d := by
  have hb := ha.trans_lt hab
  rcases hr.eq_or_lt with hr | hr
  · exact ⟨0, by simp [← hr, hd]⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hd hr) ((div_lt_one hb).mpr hab)
  rw [div_pow, div_lt_div_iff₀ (pow_pos hb n) hr, mul_comm d] at hn
  exact ⟨n, hn⟩

variable [DecidableEq X]

lemma new_member {A : Finset X} {x y : X}
    (hh : Hidden s (insert y A) x) (t : W) (win : ∀ a ∈ A, s t a < s t x) :
    s t x ≤ s t y := by
  obtain ⟨z, hz, hle⟩ := hh t
  rcases mem_insert.mp hz with rfl | hz
  · exact hle
  · exact False.elim ((win _ hz).not_ge hle)

/-- Repeating one strict victory forces equality on any appended probe. -/
theorem probe_comparison (exp : Experiment s) {A : Finset X} {x y : X}
    (nx : ¬Hidden s A x) (xy : Hidden s (insert y A) x)
    (yx : Hidden s (insert x A) y) (u : W) : s u x ≤ s u y := by
  rcases A.eq_empty_or_nonempty with h | h
  · exact new_member xy u (by simp [h])
  obtain ⟨t, nt⟩ := not_forall.mp nx
  have win (a) (ha : a ∈ A) : s t a < s t x :=
    lt_of_not_ge fun hle => nt ⟨a, ha, hle⟩
  have lower := new_member xy t win
  have tie := le_antisymm lower
    (new_member yx t (fun a ha => (win a ha).trans_le lower))
  by_contra hn
  have hp : 0 < s u x := (exp.nonneg u y).trans_lt (lt_of_not_ge hn)
  obtain ⟨a, ha, maxa⟩ := A.exists_max_image (s t) h
  obtain ⟨b, _, maxb⟩ := A.exists_max_image (s u) h
  obtain ⟨n, hn'⟩ := amplify (exp.nonneg t a) (win a ha) (exp.nonneg u b) hp
  obtain ⟨w, hw⟩ := repeat_probe exp t u n
  have victory (z) (hz : z ∈ A) : s w z < s w x := by
    rw [hw, hw]
    exact lt_of_le_of_lt
      (mul_le_mul (pow_le_pow_left₀ (exp.nonneg t z) (maxa z hz) n) (maxb z hz)
        (exp.nonneg u z) (pow_nonneg (exp.nonneg t a) _)) hn'
  have positive : 0 < s t x := (exp.nonneg t a).trans_lt (win a ha)
  have hle := new_member xy w victory
  rw [hw, hw, ← tie] at hle
  exact hn (le_of_mul_le_mul_left hle (pow_pos positive n))

theorem composition_antiExchange (exp : Experiment s)
    {c : ClosureOperator (Finset X)} (rep : Realizes s c) : AntiExchange c := by
  intro A x y nx ny xy yx
  rw [rep] at nx ny xy yx
  exact exp.distinguishes x y fun u =>
    le_antisymm (probe_comparison exp nx xy yx u) (probe_comparison exp ny yx xy u)

theorem composition_leastBases (exp : Experiment s)
    {c : ClosureOperator (Finset X)} (rep : Realizes s c) : LeastBases c :=
  antiExchange_iff_leastBases.mp (composition_antiExchange exp rep)

#print axioms probe_comparison
#print axioms composition_antiExchange
#print axioms composition_leastBases

end Replication
