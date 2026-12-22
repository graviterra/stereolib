import TetraStereo.Combinatorics.FourLawSZSixtyOne
import TetraStereo.Combinatorics.FourLawSZShiftSymmetry

namespace TetraStereo.Four.Law.Spectral.Split.Fourfold
open Midpoint Reduction Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {p : ℕ} [Fact p.Prime] {v : ZMod p → Bool}

/-- For two nonzero low moments it suffices to confine the holes
in the relevant finite interval to multiples of one integer above six. -/
theorem multiples_six (hp : Odd p) (bound : 2*(ones v).card < p)
    (two : Midpoint.B (ones v) 2 ≠ 0) (four : Midpoint.B (ones v) 4 ≠ 0)
    {d : ℕ} (big : 6 < d)
    (holes : ∀ n, Even n → 6 ≤ n → n ≤ 2*(ones v).card+4 →
       pairFourier (ones v) n = 0 → d ∣ n)
    (w : ZMod p → Bool) : parityCounts 6 v = parityCounts 6 w ↔ v ∈ views w := by
  by_cases h : (ones v).card ≤ 6
  · exact minority (by decide) (by decide) (.inl h)
  have small (n : ℕ) (lo : 0 < n) (hi : n ≤ 6) : ¬d ∣ n :=
    fun a => hi.not_gt (lt_of_lt_of_le big (Nat.le_of_dvd lo a))
  apply automatic_six hp bound two four
    (fun e => small 6 (by decide) le_rfl (holes 6 (by decide) le_rfl (by omega) e)) _ w
  intro n ev lo hi miss
  have a := holes n ev (by omega) (by omega) miss
  constructor
  · intro e
    have b := holes (n+2) (ev.add (by decide)) (by omega) (by omega) e
    exact small 2 (by decide) (by decide) ((Nat.dvd_add_right a).mp b)
  intro e
  have b := holes (n+4) (ev.add (by decide)) (by omega) (by omega) e
  exact small 4 (by decide) (by decide) ((Nat.dvd_add_right a).mp b)


/-- A scalar symmetry restricts both odd degrees separately. -/
theorem symmetric_six (hp : Odd p) (pr : PairTest v)
    (pos : 0 < (ones v).card) (bound : 2*(ones v).card < p)
    {u : ZMod p} (nu : u ≠ 0) (ne : u ≠ 1)
    (sym : ∀ a : ZMod p, let X := move (ones v) a
        (∑ b ∈ X, b) = 0 → dilate u X = X)
    (test : ∀ r j : ℕ, Odd r → Odd j → 3 ≤ r → r ≤ j → j ≤ (ones v).card →
      u^r = 1 → u^j = 1 → ∃ i, Midpoint.B (ones v) i ≠ 0 ∧
        pairFourier (ones v) (r+j+i) ≠ 0)
    (w : ZMod p → Bool) : parityCounts 6 v = parityCounts 6 w ↔ v ∈ views w := by
  apply six_test hp pr pos bound _ w
  intro a ca Y ct pc ce
  refine by_fixed_odd_weights (specialize p) ct pc ce nu ne (sym a ca) ?_
  intro r j ro jo lo le hi fr fj
  rw [move_size] at hi
  obtain ⟨i,bi,nz⟩ := test r j ro jo lo le hi fr fj
  exact ⟨i,by rwa [move_B],move_active _ a (realized (by omega) nz)⟩

theorem reflected_six (hp : Odd p) (pr : PairTest v)
    (pos : 0 < (ones v).card) (bound : 2*(ones v).card < p)
    (sym : ∀ a : ZMod p, let X := move (ones v) a
      (∑ b ∈ X, b) = 0 → Midpoint.refl X = X) (w : ZMod p → Bool) :
    parityCounts 6 v = parityCounts 6 w ↔ v ∈ views w := by
  apply six_test hp pr pos bound _ w
  intro a ca Y ct pc ce
  exact .inl (by_reflection ct (pc.aligned ce) (sym a ca))

assert_kernel_only multiples_six
assert_kernel_only symmetric_six
assert_kernel_only reflected_six
#print axioms multiples_six
#print axioms symmetric_six
#print axioms reflected_six
end
end TetraStereo.Four.Law.Spectral.Split.Fourfold
