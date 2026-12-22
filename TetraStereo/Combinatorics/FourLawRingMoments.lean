import TetraStereo.Combinatorics.FourLawRingCenter

/-! Specialization of the forbidden channels, one scalar ray at a time. -/
namespace TetraStereo.Four.Law.Spectral.Split.Fourfold.Rings
open Finset Select Reduction
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {p : ℕ} [Fact p.Prime] {v : ZMod p → Bool} {g : Steps p}

open Midpoint
variable {w : ZMod p → Bool}

theorem degree {n : ℕ} (dvd : 12 ∣ p-1) (lt : n < p)
    (e : n%12 ≠ 0) : mode p n ≠ 0 := by
  intro z
  obtain ⟨g,hg⟩ := Binary.generator (G := Steps p)
  apply mode_pos_nontrivial g hg n (by omega) (by omega)
  rw [z,AddChar.zero_apply]

theorem pair_gap (hp : Odd p) (dvd : 12 ∣ p-1) (two : pairFourier (ones v) 2 ≠ 0)
    (q : Quiet v) (vw : w ∈ views v) (n : ℕ) (hn : 0 < n) (lt : n < p)
    (h0 : n%12 ≠ 0) (h2 : n%12 ≠ 2) (h10 : n%12 ≠ 10) :
    Midpoint.B (ones w) n = 0 := by
  by_contra e
  have l := positive_live n hn (degree dvd lt h0) e
  have nz : coeff (profile v) (mode p n) 1 ≠ 0 :=
    (view_channel vw _ (⟨[0,1],by simp⟩ : Channel p 2)).mp l
  exact h10 (((band hp dvd two q nz).resolve_left h0).resolve_left h2)

theorem mixed_moment (X : Finset (ZMod p)) (n i : ℕ) (lt : i < n) :
    (∑ a ∈ X, ∑ b ∈ X, ∑ c ∈ X, (a-b)^(n-i)*(c-b)^i) =
      ∑ j : ZMod p, j^i * ∑ d : Steps p,
        d.toMul.val^n * (marks X d.toMul.val j : ZMod p) := by
  simp only [tick_sum X,mul_sum]
  rw [rays _ (by intros; simp [zero_pow (by omega : n-i ≠ 0)])]
  simp only [marks,Int.cast_sum,Int.cast_mul,mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun d _ => sum_congr rfl fun b _ => ?_
  rw [add_sub_cancel_left,add_sub_cancel_left,mul_pow,
    show d.toMul.val^n = d.toMul.val^(n-i) * d.toMul.val^i by
      rw [← pow_add,Nat.sub_add_cancel lt.le]]
  ring

theorem triple_gap (q : Quiet v) (vw : w ∈ views v)
    (miss : ∀ n, Odd n → ¬ 3 ∣ n → ¬ Live v (mode p n))
    (n : ℕ) (bad : (n%2=1 ∧ n%3 ≠ 0) ∨ n%12=6) (i : ℕ) (lt : i < n) :
    (∑ a ∈ ones w, ∑ b ∈ ones w, ∑ c ∈ ones w, (a-b)^(n-i)*(c-b)^i) = 0 := by
  have absent (l : Channel p 3) : coeff (light 3 w) (mode p n) l = 0 := by
    by_contra e
    have nz := (view_channel vw _ l).mp e
    rcases bad with h|h
    · exact miss n (Nat.odd_iff.mpr h.1) (by omega) ⟨l,nz⟩
    exact silent q h ⟨⟨l.val,l.property.trans (by decide)⟩,nz⟩
  rw [mixed_moment _ _ _ lt]
  refine sum_eq_zero fun j _ => mul_eq_zero_of_right _ ?_
  exact descend n (fun d => marks (ones w) d.toMul.val j) (marks_zero _ absent j)

assert_kernel_only pair_gap
assert_kernel_only triple_gap
#print axioms triple_gap
end
end TetraStereo.Four.Law.Spectral.Split.Fourfold.Rings
