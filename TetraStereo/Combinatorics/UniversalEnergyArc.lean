import TetraStereo.Combinatorics.UniversalEnergyArcSegments
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic.Linarith

/-!
# From small connected sets to actual continuous paths

Start with a finite chain of step functions at scale a and halve the
scale at every refinement. The successive displacements are bounded
by 2a·2⁻ⁿ. Completeness gives a limit whose distance from the nth
approximation is at most 4a·2⁻ⁿ. Its local oscillation is therefore
at most 9a·2⁻ⁿ at every n, proving continuity. Every approximant lies
in the set, so closedness is enough to retain the path in the set.

No linear interpolation, convexity, or injectivity is needed.
-/

namespace TetraStereo.Combinatorics.Universal.Energy

open Set Filter Topology

variable {X : Type} [MetricSpace X] {K S : Set X} {x y : X}

namespace Arc

theorem refinements (small : SmallConnected K) {a : ℝ} (pos : 0 < a)
    {g : ℝ → X} (start : Chain K a x y g) :
    ∃ f : ℕ → ℝ → X, f 0 = g ∧
      (∀ n : ℕ, Chain K (a*(1/2)^n) x y (f n)) ∧
      ∀ n t, dist (f n t) (f (n+1) t) ≤ (2*a)*(1/2)^n := by
  let Row := fun n : ℕ => {f // Chain K (a*(1/2)^n) x y f}
  have step (n : ℕ) (u : Row n) : ∃ v : Row (n+1),
      ∀ t, dist (u.val t) (v.val t) ≤ (2*a)*(1/2)^n := by
    have hp : 0 < a * (1/2)^(n+1) := by positivity
    obtain ⟨v,hv,close⟩ := u.property.refine small hp
    refine ⟨⟨v,hv⟩,fun t => (close t).trans ?_⟩
    rw [pow_succ]
    linarith only [show 0 < a*(1/2)^n by positivity]
  choose nextR hnext using step
  let seq : ∀ n, Row n := Nat.rec (motive := Row)
    (⟨g,by simpa using start⟩ : Row 0) nextR
  exact ⟨fun n => (seq n).val,rfl,fun n => (seq n).property,fun n => hnext n (seq n)⟩

variable [CompleteSpace X]

theorem chain_limit (small : SmallConnected K) (closed : IsClosed K) {a : ℝ} (pos : 0 < a)
    {g : ℝ → X} (start : Chain K a x y g) :
    ∃ h : ℝ → X, Continuous h ∧ h 0 = x ∧ h 1 = y ∧
      ∀ t, h t ∈ K ∧ dist (g t) (h t) ≤ 4*a := by
  obtain ⟨f,init,hf,step⟩ := refinements small pos start
  have half : (1/2 : ℝ) < 1 := by norm_num
  have cau (t : ℝ) : CauchySeq (fun n => f n t) :=
    cauchySeq_of_le_geometric _ _ half (fun n => step n t)
  choose h tend using fun t => cauchySeq_tendsto_of_complete (cau t)
  have close (n : ℕ) (t : ℝ) : dist (f n t) (h t) ≤ 4*a*(1/2)^n := by
    refine (dist_le_of_le_geometric_of_tendsto _ _ half (fun j => step j t) (tend t) n).trans ?_
    apply le_of_eq
    ring
  have cont : Continuous h := by
    rw [Metric.continuous_iff']
    intro t ε he
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos he (show 0 < 9*a by positivity)) half
    have near := (lt_div_iff₀ (show 0 < 9*a by positivity)).mp hn
    filter_upwards [(hf n).oscillation t] with s hs
    have tri := dist_triangle4 (h s) (f n s) (f n t) (h t)
    rw [dist_comm (h s) (f n s),dist_comm (f n s) (f n t)] at tri
    linarith only [tri,close n s,close n t,hs,near]
  refine ⟨h,cont,?_,?_,fun t => ⟨closed.mem_of_tendsto (tend t)
    (Eventually.of_forall fun n => (hf n).inside t),?_⟩⟩
  · apply tendsto_nhds_unique (tend 0)
    simpa only [(hf _).ends.1] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x))
  · apply tendsto_nhds_unique (tend 1)
    simpa only [(hf _).ends.2] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => y) atTop (𝓝 y))
  simpa only [init,pow_zero,mul_one] using close 0 t

end Arc

variable [CompleteSpace X]

/-- The path can stay arbitrarily near a given connected subset, even
when that subset is not closed or path connected itself. -/
theorem SmallConnected.path_near (small : SmallConnected K) (closed : IsClosed K)
    (sub : S ⊆ K) (connected : IsPreconnected S) (hx : x ∈ S) (hy : y ∈ S)
    {r : ℝ} (pos : 0 < r) :
    ∃ γ : Path x y, ∀ t, γ t ∈ K ∧ ∃ u ∈ S, dist u (γ t) < r := by
  have hp : 0 < r/6 := by positivity
  obtain ⟨g,start,near⟩ := Arc.chain_near small hp sub connected hx hy
  obtain ⟨h,cont,hx',hy',bound⟩ := Arc.chain_limit small closed hp start
  refine ⟨⟨⟨fun t => h t,cont.comp continuous_subtype_val⟩,hx',hy'⟩,fun t => ?_⟩
  obtain ⟨u,hu,dist'⟩ := near t
  refine ⟨(bound t).1,u,hu,?_⟩
  change dist u (h t) < r
  linarith only [pos,dist',dist_triangle u (g t) (h t),(bound t).2]

theorem SmallConnected.path (small : SmallConnected K) (closed : IsClosed K)
    (connected : IsPreconnected K) {x y : X} (hx : x ∈ K) (hy : y ∈ K) :
    JoinedIn K x y := by
  obtain ⟨p,hp⟩ := small.path_near closed (Subset.refl K) connected hx hy one_pos
  exact ⟨p,fun t => (hp t).1⟩

assert_kernel_only Arc.refinements
assert_kernel_only Arc.chain_limit
assert_kernel_only SmallConnected.path_near
assert_kernel_only SmallConnected.path

end TetraStereo.Combinatorics.Universal.Energy
