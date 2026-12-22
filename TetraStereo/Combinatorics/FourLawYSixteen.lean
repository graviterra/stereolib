import TetraStereo.Combinatorics.FourLawYCommon
import TetraStereo.Combinatorics.FourLawYMirror

namespace TetraStereo.Four.Law.Spectral.Split
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {p : ℕ} [Fact p.Prime] {x y : ZMod p → Bool}

theorem aligned (hp : Odd p) (same : wt x = wt y)
    (eq : scans 16 x = scans 16 y) : x ∈ views y := by
  have rev2 : Select.rev p + Select.rev p = 0 := by
    change Additive.ofMul ((-1 : (ZMod p)ˣ)*(-1)) = Additive.ofMul 1
    rw [neg_one_mul,neg_neg]
  by_cases odd : ∃ t : AddChar (Steps p) ℂ, t (Select.rev p) = -1 ∧
      ∃ i, coeff (light 3 x) t i ≠ 0
  · obtain ⟨t,ht,i,live⟩ := odd
    have deck : Deck 5 (light 3 x) (light 3 y) :=
      light_deck (by decide) (by decide) same (no_tie hp _) eq
    obtain ⟨a,ha⟩ := even_phase (light_rat 3 x) (light_rat 3 y) deck _ rev2 ht i live
    have v : y ∈ views x := Select.from_even hp (-a) (by rwa [neg_neg])
    exact cutoff.mp le_rfl _ _ (view_eq v (orderAt p)).symm
  apply mirror_sixteen hp x y same eq
  have fixed : (fun d => light 3 x (Select.rev p + d)) = light 3 x := by
    apply separate
    intro s i
    refine (coeff_translate _ s i (Select.rev p)).trans ?_
    rw [show -(Select.rev p) = Select.rev p from neg_eq_of_add_eq_zero_right rev2]
    rcases Select.reversal s with a|a
    · rw [a,one_mul]
    have b : coeff (light 3 x) s i = 0 := by
      by_contra fail
      exact odd ⟨s,a,i,fail⟩
    rw [b,mul_zero]
  intro d
  rw [add_comm];exact congrFun fixed d

/-- A uniform bound for every prime, including two. -/
theorem sixteen (p : ℕ) [Fact p.Prime] : orderAt p ≤ 16 := by
  rcases (Fact.out : p.Prime).eq_two_or_odd with rfl|h
  · exact cutoff.mpr (minority_bound (by decide) (by decide) (by decide))
  have hp := Nat.odd_iff.mpr h
  apply cutoff.mpr
  intro v w eq
  rcases wt_layer (project_scans (by decide : 2 ≤ 16) eq.symm) with e|e
  · exact aligned hp e eq
  have fy : flip w ∈ views w := by
    apply has_view.mpr
    refine ⟨0,1,Or.inr ?_⟩
    funext i;simp [flip,step]
  have q := aligned hp e (eq.trans (view_eq fy 16).symm)
  exact (cutoff (n := p) (k := orderAt p)).mp le_rfl v w
    ((view_eq q _).trans (view_eq fy _))

theorem parity_sixteen (p : ℕ) [Fact p.Prime] (x y : ZMod p → Bool) :
    parityCounts 16 x = parityCounts 16 y ↔ x ∈ views y :=
  (exact_parity (by decide : Even 16) (by decide)).mp (sixteen p) x y

theorem progression (p : ℕ) [Fact p.Prime] (h : 5 ∣ p-1) :
    6 ≤ orderAt p ∧ orderAt p ≤ 16 :=
  ⟨Anchor.Resolve.Seven.Decagon.six_needed h,sixteen p⟩

assert_kernel_only aligned
assert_kernel_only sixteen
assert_kernel_only parity_sixteen
assert_kernel_only progression
#print axioms sixteen
#print axioms parity_sixteen
#print axioms progression

end
end TetraStereo.Four.Law.Spectral.Split
