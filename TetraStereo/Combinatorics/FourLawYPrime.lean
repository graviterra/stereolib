import TetraStereo.Combinatorics.FourLawYMoments
import TetraStereo.Combinatorics.FourLawYCards
import Mathlib.NumberTheory.PrimesCongruentOne

namespace TetraStereo.Four.Law.Spectral.Anchor.Resolve.Seven
open Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000


namespace Decagon
variable {p : ℕ} [Fact p.Prime] {t : ZMod p}
set_option maxHeartbeats 4000000
theorem obstruction (h : Eq10 t) :
    (central 2 (left t)^2 * central 4 (right t) -
      central 2 (right t)^2 * central 4 (left t)) * (11-7*golden t) = -2^4*5^7 := by
  obtain ⟨m,n,r,s⟩ := moments h
  rw [m,n,r,s]
  have g : golden t^2 - golden t - 1 = 0 := by
    unfold golden
    unfold Eq10 at h
    linear_combination (t^2-t-1)*h
  linear_combination (-5530000*golden t^2 + 2005000*golden t - 1745000)*g

theorem apart (hp : 10 < p) (h : Eq10 t) : left t ∉ views (right t) := by
  intro inView
  obtain ⟨a,u,e|e⟩ := has_view.mp inView
  · have two := covariant a u e (sizes h).1 2
    have four := covariant a u e (sizes h).1 4
    have z := obstruction h
    rw [two,four,show central 2 (left t)^2 * (u.val^4 * central 4 (left t)) -
      (u.val^2 * central 2 (left t))^2 * central 4 (left t) = 0 by ring,zero_mul] at z
    have nz (n : ℕ) (pos : 0 < n) (lt : n < p) : (n : ZMod p) ≠ 0 :=
      fun h0 => Nat.not_dvd_of_pos_of_lt pos lt ((ZMod.natCast_eq_zero_iff n p).mp h0)
    have h2 : (2 : ZMod p) ≠ 0 := by simpa using nz 2 (by decide) (by omega)
    have h5 : (5 : ZMod p) ≠ 0 := by simpa using nz 5 (by decide) (by omega)
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 4 h2)) (pow_ne_zero 7 h5) z.symm
  · have w := congrArg wt e
    rw [wt_flip,wt_step,wt_card,wt_card,(sizes h).1,(sizes h).2] at w
    have big : (10 : ℝ) < p := by exact_mod_cast hp
    norm_num at w
    linarith

/-- The same two five-mark words tie through order five and separate at six. -/
theorem witnesses (hp : 10 < p) (h : Eq10 t) :
    scans 5 (left t) = scans 5 (right t) ∧ left t ∉ views (right t) ∧
    parityCounts 6 (left t) ≠ parityCounts 6 (right t) := by
  refine ⟨five h,apart hp h,fun e => apart hp h ?_⟩
  exact (minority (by decide) (by decide) (.inl (by rw [(sizes h).1]; decide))).mp e

theorem six_needed (hp : 5 ∣ p-1) : 6 ≤ orderAt p := by
  have prime := (Fact.out : p.Prime)
  have hp2 := prime.two_le
  have ne : p ≠ 6 := by
    intro e
    rw [e] at prime
    exact (by decide : ¬ Nat.Prime 6) prime
  obtain ⟨t,h⟩ := exists_t hp
  exact lower (five h) (apart (by omega) h)

theorem infinitely_many :
    Set.Infinite {p : ℕ | ∃ h : p.Prime, letI : Fact p.Prime := ⟨h⟩; 6 ≤ orderAt p} := by
  refine (Nat.infinite_setOf_prime_modEq_one (k := 5) (by decide)).mono ?_
  rintro p ⟨prime,mod5⟩
  letI : Fact p.Prime := ⟨prime⟩
  exact ⟨prime,six_needed ((Nat.modEq_iff_dvd' prime.pos).mp mod5.symm)⟩

assert_kernel_only obstruction
assert_kernel_only apart
assert_kernel_only witnesses
assert_kernel_only six_needed
assert_kernel_only infinitely_many
#print axioms witnesses
#print axioms six_needed
#print axioms infinitely_many
end Decagon

end
end TetraStereo.Four.Law.Spectral.Anchor.Resolve.Seven
