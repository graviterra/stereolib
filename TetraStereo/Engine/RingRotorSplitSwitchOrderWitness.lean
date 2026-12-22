import TetraStereo.Engine.RingRotorSplitSwitchOrderSlope

/-! # Permuting a fixed multiset of step ratios and visited products -/
set_option autoImplicit false
noncomputable section
open Filter Topology
namespace TetraStereo.Engine.RingSaddle.Response.Order

/-- The cumulative products at the *ends* of the rows. -/
def visits : Word → ℝ → List ℝ
  | [], _ => []
  | (r,_) :: w, p => (p*r) :: visits w (p*r)

theorem pair_visits (a z : ℝ) {r : ℝ} (hr : 0 < r) (w : Word) :
    visits (block a z r ++ w) 1 = [r,1] ++ visits w 1 := by
  simp [block,visits,hr.ne']

theorem same_visits (a : ℝ) {z : ℝ} (hz : 0 < z) :
    List.Perm (visits (rising a z) 1) (visits (falling a z) 1) := by
  have hi := inv_pos.mpr hz
  have hs := sq_pos_of_pos hz
  have hj := inv_pos.mpr hs
  have h (r : ℝ) (hr : 0 < r) : visits (block a z r) 1 = [r,1] := by
    simpa [visits] using pair_visits a z hr []
  unfold rising falling up down top bottom
  rw [pair_visits a z hi,pair_visits a z hz,pair_visits a z hj,h _ hs,
    pair_visits a z hz,pair_visits a z hi,pair_visits a z hs,h _ hj,
    ← List.append_assoc,← List.append_assoc [z,1]]
  exact List.Perm.append List.perm_append_comm List.perm_append_comm

def gainAt (M : Launch.Scheme) (q d : ℝ) (w : Word) :=
  M.information (scale 4 w) q d / M.information (scale 1 w) q d

theorem opposite (M : Launch.Scheme) (q d : ℝ) (ha : 0 ≤ M.a)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ z : ℝ, 0 < z ∧ z < δ ∧
    let u := rising M.a z
    let v := falling M.a z
    u.Perm v ∧ (visits u 1).Perm (visits v 1) ∧ W M.a u = W M.a v ∧ Q u = Q v ∧
      2 < gainAt M q d u ∧ gainAt M q d v < 2 := by
  let z : ℕ → ℝ := fun n => 1 / ((n:ℝ)+1)
  have hz : Tendsto z atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp : ∀ᶠ n in atTop, 0 < z n := Eventually.of_forall fun n => by unfold z; positivity
  obtain ⟨h₁,h₂⟩ := physical_halving M q d ha hp hz
  obtain ⟨n,hn,hd,hr,hf⟩ := (hp.and ((hz.eventually (gt_mem_nhds hδ)).and
    ((h₁.eventually (lt_mem_nhds (by norm_num : (2:ℝ) < 5/2))).and
      (h₂.eventually (gt_mem_nhds (by norm_num : (8:ℝ)/5 < 2)))))).exists
  obtain ⟨hs,hw,hq⟩ := matched M.a hn
  exact ⟨z n,hn,hd,hs,same_visits M.a hn,hw,hq,hr,hf⟩

assert_kernel_only same_visits
assert_kernel_only opposite
end TetraStereo.Engine.RingSaddle.Response.Order
