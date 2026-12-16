import TetraStereo.Combinatorics.FourExtremal

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

variable {n k : ℕ} [NeZero n] {w v : ZMod n → Bool}

variable {t l : ℕ}

/-- Number of distinct affine/color views where a nonnegative test fires. -/
def active (u : ZMod n → Bool) (f : Scalar n) : Finset (ZMod n → Bool) :=
  (views u).filter (fun x => 0 < f x)

def weighted (u : ZMod n → Bool) (f : Scalar n) (x : ZMod n → Bool) : ℝ :=
  (freq (frames n) (view u) x : ℝ) * f x

theorem active_eq (u : ZMod n → Bool) (f : Scalar n) :
    active u f = univ.filter (fun x => 0 < weighted u f x) := by
  ext x
  simp only [active,views,mem_filter,← hits,mem_univ,true_and,weighted]
  constructor
  · exact fun h => mul_pos (by exact_mod_cast h.1) h.2
  intro h
  rcases (mul_pos_iff.mp h) with g|g
  · exact ⟨by exact_mod_cast g.1,g.2⟩
  exact False.elim ((Nat.cast_nonneg _).not_gt g.1)

theorem local_population (eq : scans (t+l) w = scans (t+l) v)
    {f : Scalar n} (hf : Order raw t f) (pos : ∀ x, 0 ≤ f x)
    (size : (active w f).card < 2^l) : weighted w f = weighted v f := by
  rw [active_eq] at size
  refine sparse_law _ _ (fun x => mul_nonneg (Nat.cast_nonneg _) (pos x)) ?_ size
  intro g hg
  have a := unit_pool eq (hf.mul hg)
  rw [← views_sum,← views_sum,regroup _ (view w) (fun x => f x*g x),
    regroup _ (view v) (fun x => f x*g x)] at a
  simpa only [weighted,mul_assoc] using a

theorem common {x : ZMod n → Bool} (a : x ∈ views w) (b : x ∈ views v) :
    w ∈ views v := by
  have sym {y z : ZMod n → Bool} (h : y ∈ views z) (k : ℕ) :
      scans k y = scans k z := by
    rw [equivalence]
    intro f _ s
    obtain ⟨u,d,rfl|rfl⟩ := has_view.mp h
    · exact s.affine u d _
    rw [s.blind,s.affine]
  exact (views_exact (Nat.lt_two_pow_self (n := (views w).card))).mp
    ((sym a _).symm.trans (sym b _))

/-- A sufficiently rare event in just one orbit makes full identification
    possible. The event may be chosen after the uniform measurements. -/
theorem local_recovery {f : Scalar n} (hf : Order raw t f) (pos : ∀ x, 0 ≤ f x)
    (hit : (active w f).Nonempty) (size : (active w f).card < 2^l) :
    scans (t+l) w = scans (t+l) v ↔ w ∈ views v := by
  constructor
  · intro eq
    obtain ⟨x,hx⟩ := hit
    have hy := hx
    rw [active_eq,local_population eq hf pos size,← active_eq] at hy
    exact common (mem_filter.mp hx).1 (mem_filter.mp hy).1
  intro h
  rw [equivalence]
  intro g _ s
  obtain ⟨a,d,rfl|rfl⟩ := has_view.mp h
  · exact s.affine a d _
  rw [s.blind,s.affine]

/-- No fifth-order measurements are needed to extend an isolated fourth-order
    observation to the entire configuration. -/
theorem same_order {f : Scalar n} (even : Even t) (hf : Order raw t f)
    (pos : ∀ x, 0 ≤ f x) (unique : (active w f).card = 1) :
    scans t w = scans t v ↔ w ∈ views v := by
  rw [← parity even]
  exact local_recovery hf pos (card_pos.mp (by omega)) (by omega)

assert_kernel_only same_order
assert_kernel_only local_recovery

end
end TetraStereo.Four
