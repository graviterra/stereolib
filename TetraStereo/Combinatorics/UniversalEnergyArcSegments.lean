import TetraStereo.Combinatorics.UniversalEnergyArcBasic

/-!
# Refinable chains in a metric space

Each leaf joins two points within one small preconnected set by a step
function. Binary concatenation records exactly where each leaf lives in
the real parameter. At every scale the function stays in the ambient
set, has the specified endpoints, and has locally bounded oscillation
even at the seams. Only its eventual limit must be continuous.
-/

namespace TetraStereo.Combinatorics.Universal.Energy.Arc

open Set Filter Topology

variable {X : Type} [MetricSpace X]

noncomputable def jump (x y : X) (t : ℝ) := if t = 1 then y else x

noncomputable def paste (f g : ℝ → X) (t : ℝ) := if 2*t ≤ 1 then f (2*t) else g (2*t-1)

inductive Chain (K : Set X) (ε : ℝ) : X → X → (ℝ → X) → Prop where
  | leaf {S : Set X} {x y : X} (sub : S ⊆ K) (conn : IsPreconnected S)
      (hx : x ∈ S) (hy : y ∈ S) (diam : ∀ u ∈ S, ∀ v ∈ S, dist u v ≤ ε) :
      Chain K ε x y (jump x y)
  | join {x y z : X} {f g : ℝ → X} (l : Chain K ε x y f) (r : Chain K ε y z g) :
      Chain K ε x z (paste f g)

variable {K S : Set X} {ε δ : ℝ} {x y : X} {f : ℝ → X}

omit [MetricSpace X] in
private theorem jump_mem (hx : x ∈ S) (hy : y ∈ S) (t : ℝ) : jump x y t ∈ S := by
  rw [jump]
  split <;> assumption

theorem Chain.ends (h : Chain K ε x y f) : f 0 = x ∧ f 1 = y := by
  induction h with
  | leaf => simp [jump]
  | join _ _ ih ig => norm_num [paste,ih.1,ig.2]

theorem Chain.inside (h : Chain K ε x y f) (t : ℝ) : f t ∈ K := by
  induction h generalizing t with
  | leaf sub _ hx hy => exact sub (jump_mem hx hy t)
  | join _ _ ih ig =>
    rw [paste]
    split
    · exact ih _
    exact ig _

/-- Local oscillation holds with the same radius at a join, because the
two one-sided values agree there. -/
theorem Chain.oscillation (h : Chain K ε x y f) (t : ℝ) :
    ∀ᶠ s in 𝓝 t, dist (f t) (f s) ≤ ε := by
  induction h generalizing t with
  | leaf _ _ hx hy span =>
    exact Eventually.of_forall fun s => span _ (jump_mem hx hy t) _ (jump_mem hx hy s)
  | @join x y z f g l r ih ig =>
    have hl : Continuous (fun s : ℝ => 2*s) := continuous_const.mul continuous_id
    have hr : Continuous (fun s : ℝ => 2*s-1) := hl.sub continuous_const
    have le : ∀ᶠ s in 𝓝 t, dist (f (2*t)) (f (2*s)) ≤ ε := (hl.tendsto t).eventually (ih _)
    have re : ∀ᶠ s in 𝓝 t, dist (g (2*t-1)) (g (2*s-1)) ≤ ε :=
      (hr.tendsto t).eventually (ig _)
    rcases lt_trichotomy (2*t) 1 with lt|eq|gt
    · have near : ∀ᶠ s in 𝓝 t, 2*s < 1 := (hl.tendsto t).eventually (gt_mem_nhds lt)
      filter_upwards [le,near] with s hs sl
      rwa [paste,paste,if_pos lt.le,if_pos sl.le]
    · have right : ∀ᶠ s in 𝓝 t, dist (f (2*t)) (g (2*s-1)) ≤ ε := by
        rw [eq,l.ends.2,← r.ends.1]
        simpa only [eq,sub_self] using re
      filter_upwards [le,right] with s hs sr
      rw [paste,paste,if_pos eq.le]
      split <;> assumption
    have near : ∀ᶠ s in 𝓝 t, 1 < 2*s := (hl.tendsto t).eventually (lt_mem_nhds gt)
    filter_upwards [re,near] with s hs sg
    rwa [paste,paste,if_neg gt.not_ge,if_neg sg.not_ge]

/-- Along any connected subset S, small steps can be concatenated so
that every value stays within ε of some point of S. -/
theorem chain_near (small : SmallConnected K) (he : 0 < ε) (sub : S ⊆ K)
    (conn : IsPreconnected S) (hx : x ∈ S) (hy : y ∈ S) :
    ∃ f, Chain K ε x y f ∧ ∀ t, ∃ u ∈ S, dist u (f t) ≤ ε := by
  obtain ⟨r,pos,near⟩ := small ε he
  let P := fun x y => ∃ f, Chain K ε x y f ∧ ∀ t, ∃ u ∈ S, dist u (f t) ≤ ε
  apply conn.induction₂' P _ _ hx hy
  · intro a ha
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds a pos)] with b hb close
    obtain ⟨T,inc,hc,bt,at',diam⟩ := near b (sub hb) a (sub ha) close
    exact ⟨⟨_,.leaf inc hc at' bt diam,fun t =>
        ⟨a,ha,diam _ at' _ (jump_mem at' bt t)⟩⟩,
      ⟨_,.leaf inc hc bt at' diam,fun t =>
        ⟨b,hb,diam _ bt _ (jump_mem bt at' t)⟩⟩⟩
  rintro a b c _ _ _ ⟨f,hf,nf⟩ ⟨g,hg,ng⟩
  refine ⟨paste f g,.join hf hg,fun t => ?_⟩
  rw [paste]
  split
  · exact nf _
  exact ng _

theorem Chain.refine (h : Chain K ε x y f) (small : SmallConnected K) (hd : 0 < δ) :
    ∃ g, Chain K δ x y g ∧ ∀ t, dist (f t) (g t) ≤ ε + δ := by
  induction h with
  | leaf sub conn hx hy diam =>
    obtain ⟨g,hg,ng⟩ := chain_near small hd sub conn hx hy
    refine ⟨g,hg,fun t => ?_⟩
    obtain ⟨u,hu,close⟩ := ng t
    exact (dist_triangle _ u _).trans (add_le_add (diam _ (jump_mem hx hy t) _ hu) close)
  | join _ _ ih ig =>
    obtain ⟨u,hu,nu⟩ := ih
    obtain ⟨v,hv,nv⟩ := ig
    refine ⟨paste u v,.join hu hv,fun t => ?_⟩
    rw [paste,paste]
    split
    · exact nu _
    exact nv _

assert_kernel_only Chain.ends
assert_kernel_only Chain.inside
assert_kernel_only Chain.oscillation
assert_kernel_only chain_near
assert_kernel_only Chain.refine

end TetraStereo.Combinatorics.Universal.Energy.Arc
