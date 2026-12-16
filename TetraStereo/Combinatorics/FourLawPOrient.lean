import TetraStereo.Combinatorics.FourLawPOrbit

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
variable {n : ℕ} [NeZero n]

variable {a b k : ℕ} {x y : ZMod n → Bool}

def StepBound (n a b : ℕ) [NeZero n] : Prop :=
  ∀ x y : ZMod n → Bool, Deck b (light a y) (light a x) →
    ∃ g : Steps n, light a x = fun u => light a y (g+u)

theorem step_of_rank {d : ℕ} (r : RankLe (Steps n) d) (hd : 0 < d) (a : ℕ) :
    StepBound n a (3*(d+1)) :=
  fun x y eq => reconstruct r hd (light_rat a y) (light_rat a x) eq

theorem light_aligned (ht : TranslationBound n a) (hq : StepBound n a b)
    (ev : Even k) (sz : a*b ≤ k)
    (same : wt x = wt y) (ub : wt x ≠ wt (flip x)) (eq : scans k x = scans k y) :
    y ∈ views x := by
  obtain ⟨g,hg⟩ := hq y x (light_deck ev sz same ub eq)
  obtain ⟨i,hi⟩ := ht y (step 0 g.toMul x) (by
    intro L hL
    have e := congrFun (congrFun hg 0) (⟨L,hL⟩ : Channel n a)
    rw [add_zero] at e
    change (trans L (step 0 1 y) : ℂ) = (trans L (step 0 g.toMul x) : ℂ) at e
    rw [roll] at e
    exact Complex.ofReal_injective e)
  apply has_view.mpr
  refine ⟨i*g.toMul.val,g.toMul,Or.inl ?_⟩
  rw [hi]
  funext j
  simp [step,add_mul]

theorem no_tie (hn : Odd n) (x : ZMod n → Bool) : wt x ≠ wt (flip x) := by
  intro h
  have t : wt x + wt x = (n : ℝ) := by rw [wt_flip] at h;linarith
  rw [wt_card] at t
  have a : (ones x).card + (ones x).card = n := by exact_mod_cast t
  obtain ⟨m,hm⟩ := hn
  omega

theorem odd_compose (ht : TranslationBound n a) (hq : StepBound n a b)
    (hn : Odd n) (ev : Even k) (two : 2 ≤ k) (sz : a*b ≤ k) :
    orderAt n ≤ k := by
  apply cutoff.mpr
  intro x y eq
  rcases wt_layer (project_scans two eq.symm) with h|h
  · exact light_aligned ht hq ev sz h.symm (no_tie hn _) eq.symm
  have fy : flip y ∈ views y := by
    apply has_view.mpr
    refine ⟨0,1,Or.inr ?_⟩
    funext j; simp [flip,step]
  have e := light_aligned ht hq ev sz h.symm (no_tie hn _) ((view_eq fy k).trans eq.symm)
  exact (cutoff (n := n) (k := orderAt n)).mp le_rfl x y
    ((view_eq e _).trans (view_eq fy _))

theorem prime_steps (p : ℕ) [Fact p.Prime] : RankLe (Steps p) 1 := by
  exact additive_cyclic

theorem prime_eighteen (p : ℕ) [Fact p.Prime] (hp : Odd p) : orderAt p ≤ 18 :=
  odd_compose (prime_inner p) (step_of_rank (prime_steps p) (by decide) 3)
    hp (by decide) (by decide) (by decide)

assert_kernel_only odd_compose
assert_kernel_only prime_eighteen
#print axioms prime_eighteen

end Spectral

end Law

end
end TetraStereo.Four
