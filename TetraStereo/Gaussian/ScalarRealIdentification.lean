import TetraStereo.Gaussian.ScalarRealAtoms
import TetraStereo.Gaussian.ScalarRealPair
import TetraStereo.Gaussian.ScalarRealLaw

/-!
# Graviterra — recovering two unordered shares from the real law

The finite mass is the sum of the two shares. The reciprocal lower
endpoint gives their maximum. These two data distinguish precisely
the unordered pair, including a vanishing share.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain History MeasureTheory
variable {S : Hat.System} {D : Old (Space S)} {A B U X Y : Space S →+ Space S}
  {a b c d : ℝ}

theorem determined_by_cut (ha : 0 ≤ a) (hb : 0 ≤ b)
    (e : ∀ q : ℝ, q*a ≤ 1 ↔ q*b ≤ 1) : a = b := by
  by_contra g
  have pos : 0 < a+b := by rcases lt_or_gt_of_ne g with h|h <;> linarith only [ha,hb,h]
  have h := e (2/(a+b))
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ pos,div_le_iff₀ pos] at h
  rcases lt_or_gt_of_ne g with r|r
  · exact (not_le.mpr (by linarith only [r])) (h.mp (by linarith only [r]))
  exact (not_le.mpr (by linarith only [r])) (h.mpr (by linarith only [r]))

variable [Module ℚ (Space S)] (hd : InAmbient (ambient S) D)
  (cl : ScalarGenerated.Closed (ambient S) D) (l : WithLinear D ℚ)
  (mix : Mixture D A B U X a b) (keep : Preserves D X)
include hd cl l mix keep

theorem Mixture.real_curve :
    curve D X = fun q => max (q*a-1) 0 + max (q*b-1) 0 := by
  funext q
  rcases le_total 1 q with e|e
  · exact mix.real_formula hd cl l keep e
  have u := mul_le_of_le_one_left mix.a_pos e
  have v := mul_le_of_le_one_left mix.b_pos e
  rw [vanish hd cl keep _ e,
    max_eq_right (by linarith only [u,mix.b_pos,mix.rest] : q*a-1 ≤ 0),
    max_eq_right (by linarith only [v,mix.a_pos,mix.rest] : q*b-1 ≤ 0),zero_add]

theorem Mixture.real_law :
    law D X hd cl keep = RealDegree.componentLaw a + RealDegree.componentLaw b := by
  apply (History.real_law hd cl keep).unique
  rw [mix.real_curve hd cl l keep]
  exact RealDegree.pair mix.a_pos mix.b_pos (by linarith only [mix.rest])

theorem Mixture.infinite :
    (distribution hd cl l mix.evaluated keep).infinity = 1-a-b := by
  rw [History.infinity hd cl l mix.evaluated keep,mix.real_law hd cl l keep]
  exact RealDegree.pair_missing mix.a_pos mix.b_pos

theorem Mixture.real_rate : ScalarIteration.rate D X = max a b := by
  apply determined_by_cut (rate_nonneg hd mix.evaluated) (le_max_of_le_left mix.a_pos)
  intro q
  rw [← History.cutoff hd cl mix.evaluated keep l mix.generic,mix.real_curve hd cl l keep]
  have h : max (q*a-1) 0 + max (q*b-1) 0 = 0 ↔ q*a ≤ 1 ∧ q*b ≤ 1 := by
    rw [add_eq_zero_iff_of_nonneg (le_max_right _ _) (le_max_right _ _)]
    simp
  rw [h]
  rcases le_total 0 q with hq|hq
  · rw [mul_max_of_nonneg _ _ hq,max_le_iff]
  have k {s : ℝ} (hs : 0 ≤ s) : q*s ≤ 1 := (mul_nonpos_of_nonpos_of_nonneg hq hs).trans zero_le_one
  exact iff_of_true ⟨k mix.a_pos,k mix.b_pos⟩ (k (le_max_of_le_left mix.a_pos))

theorem Mixture.law_iff (other : Mixture D A B U Y c d) (ky : Preserves D Y) :
    law D X hd cl keep = law D Y hd cl ky ↔
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro e
    have g := RealDegree.pair_missing mix.a_pos mix.b_pos
    rw [← mix.real_law hd cl l keep,e,other.real_law hd cl l ky,
      RealDegree.pair_missing other.a_pos other.b_pos] at g
    have m : max a b = max c d := by
      rw [← mix.real_rate hd cl l keep,← other.real_rate hd cl l ky]
      apply determined_by_cut (rate_nonneg hd mix.evaluated) (rate_nonneg hd other.evaluated)
      intro q
      rw [← first_mass hd cl l mix.evaluated keep mix.generic,
        ← first_mass hd cl l other.evaluated ky other.generic,e]
    rw [max_def,max_def] at m
    split_ifs at m
    · exact Or.inl ⟨by linarith only [g,m],m⟩
    · exact Or.inr ⟨by linarith only [g,m],m⟩
    · exact Or.inr ⟨m,by linarith only [g,m]⟩
    exact Or.inl ⟨m,by linarith only [g,m]⟩
  rw [mix.real_law hd cl l keep,other.real_law hd cl l ky]
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · rfl
  exact add_comm _ _

#print axioms determined_by_cut
#print axioms Mixture.real_curve
#print axioms Mixture.real_law
#print axioms Mixture.infinite
#print axioms Mixture.real_rate
#print axioms Mixture.law_iff

end Graviterra.ScalarIteration
end
