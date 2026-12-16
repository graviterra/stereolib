import TetraStereo.Combinatorics.FourLawMoment

namespace TetraStereo.Four
open Finset
section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law
variable {n k : ℕ} [NeZero n] {w v : ZMod n → Bool}

/-- An exact finite test at a given length, expressed only in integer moments. -/
def good (n : ℕ) [NeZero n] (k : ℕ) : Prop :=
  ∀ x y : ZMod n → Bool, Tie k x y → Tie (2*n) x y

instance (n : ℕ) [NeZero n] (k : ℕ) : Decidable (good n k) := by
  unfold good; infer_instance

def orderAt (n : ℕ) [NeZero n] : ℕ :=
  ((range (2*n)).filter fun k => ¬ good n k).card

def Resolves (n : ℕ) [NeZero n] (k : ℕ) :=
  ∀ x y : ZMod n → Bool, scans k x = scans k y → x ∈ views y

theorem minority_bound (e : Even k) (two : 2 ≤ k) (h : n < 2*k+2) : Resolves n k := by
  intro x y eq
  apply (minority e two ?_).mp ((one_arity e (by omega)).mpr eq)
  have z := wt_flip x
  rw [wt_card,wt_card] at z
  have a : (ones (flip x)).card + (ones x).card = n := by
    exact_mod_cast (eq_sub_iff_add_eq.mp z)
  omega

theorem cap (n : ℕ) [NeZero n] : Resolves n (2*n) := by
  have := NeZero.pos n
  exact minority_bound (even_two_mul _) (by omega) (by omega)

theorem ok : good n k ↔ Resolves n k := by
  constructor
  · exact fun h x y e => cap n x y (moment_law.mp (h x y (moment_law.mpr e)))
  exact fun h x y t => moment_law.mpr (view_eq (h x y (moment_law.mp t)) _)

theorem increase {l : ℕ} (h : k ≤ l) (r : Resolves n k) : Resolves n l :=
  fun x y e => r x y (project_scans h e)

theorem cutoff : orderAt n ≤ k ↔ Resolves n k := by
  constructor
  · intro h
    by_contra bad
    have b : k < 2*n := lt_of_not_ge fun e => bad (increase e (cap n))
    have t : range (k+1) ⊆ (range (2*n)).filter fun j => ¬ good n j := by
      intro j hj
      have u := mem_range.mp hj
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),fun g =>
        bad (increase (by omega : j ≤ k) (ok.mp g))⟩
    have z := card_le_card t
    rw [card_range] at z
    exact Nat.not_succ_le_self k (z.trans h)
  intro r
  have t : ((range (2*n)).filter fun j => ¬ good n j) ⊆ range k := by
    intro j hj
    apply mem_range.mpr
    exact lt_of_not_ge fun e => (mem_filter.mp hj).2 (ok.mpr (increase e r))
  exact (card_le_card t).trans (card_range k).le

theorem exact_order : orderAt n ≤ k ↔ ∀ x y : ZMod n → Bool,
    record k x = record k y ↔ x ∈ views y := by
  rw [cutoff]
  exact ⟨fun r x y => complete_record.trans
    ⟨r x y,fun t => view_eq t k⟩,fun r x y e => (r x y).mp (complete_record.mpr e)⟩

theorem even_order (n : ℕ) [NeZero n] : Even (orderAt n) := by
  rcases Nat.even_or_odd (orderAt n) with h|⟨m,h⟩
  · exact h
  exfalso
  have r := (cutoff (n := n)).mp le_rfl
  rw [h] at r
  have t : Resolves n (2*m) := fun x y e => r x y ((parity (even_two_mul _)).mpr e)
  have := cutoff.mpr t
  omega

theorem lower {k : ℕ} (e : scans k w = scans k v) (b : w ∉ views v) :
    k < orderAt n := lt_of_not_ge fun t => b (cutoff.mp t w v e)

assert_kernel_only exact_order
assert_kernel_only even_order

end Law

end
end TetraStereo.Four
