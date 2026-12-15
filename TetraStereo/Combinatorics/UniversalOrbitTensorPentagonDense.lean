import TetraStereo.Combinatorics.UniversalOrbitTensorPentagonRank
import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Dense continuation probes suffice even for strict tolerance windows

Given any finite sample of left inputs, a *nonempty open interval*
of negative probes singles out the least input at strict tolerances
and misses every larger sampled input even at weak tolerances.
Thus for a positive window width, restricting right probes to a dense
set, even just the rationals, preserves continuum algebraic row rank.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut.Pentagon
open Set Cardinal Filter
open scoped Topology

def Strict (lo hi : ℚ) (i : Input) (v : ℝ) :=
  v ∈ Ioo (-1:ℝ) 0 ∧ sep i.val v ∈ Ioo (lo:ℝ) hi

def Band (lo hi : ℚ) (S : Input → ℝ → Prop) : Prop :=
  (∀ i v, Strict lo hi i v → S i v) ∧ (∀ i v, S i v → sep i.val v ≤ hi)

theorem strict_band (lo hi : ℚ) : Band lo hi (Strict lo hi) :=
  ⟨fun _ _ => id,fun _ _ h => h.2.2.le⟩

theorem weak_band (lo hi : ℚ) (neg : Bool) :
    Band lo hi (fun i v => relation lo hi neg i (atValue v)) := by
  constructor
  · intro i v p
    exact (future_iff ..).mpr ⟨fun _ => p.1,p.2.1.le,p.2.2.le⟩
  intro i v p
  exact ((future_iff ..).mp p).2.2

variable {lo hi : ℚ} (h : Window lo hi) (gap : lo < hi)

include h gap

theorem Window.isolating_interval (i : Input) (s : Finset Input) :
    ∃ a b : ℝ, a < b ∧ ∀ v ∈ Ioo a b,
      Strict lo hi i v ∧ ∀ j ∈ s, i < j → (hi:ℝ) < sep j.val v := by
  have hk : (hi:ℝ) < 2 := by exact_mod_cast h.below
  obtain ⟨a,ha,r⟩ := root (k := hi) (by exact_mod_cast h.above) hk i.property
  have ct (k : ℝ) (j : Input) : Continuous (residual k j.val) := by
    unfold residual
    fun_prop
  have ok : ∀ᶠ v in 𝓝 a, 0 < residual lo i.val v :=
    (ct lo i).continuousAt.eventually <| lt_mem_nhds <| by
      apply lt_of_not_ge
      rw [(signs ..).1, (exact_sep ..).mp r]
      exact not_le.mpr (by exact_mod_cast gap)
  have above : ∀ᶠ v in 𝓝 a, ∀ j ∈ s, i < j → 0 < residual hi j.val v := by
    apply (eventually_all_finset _).mpr
    intro j _
    by_cases lt : i < j
    · have p : 0 < residual hi j.val a :=
        r.symm.trans_lt (increasing hk i.property.1 (show i.val < j.val from lt) ha.2)
      exact ((ct hi j).continuousAt.eventually (lt_mem_nhds p)).mono fun _ e _ => e
    exact Eventually.of_forall fun _ g => (lt g).elim
  have near : ∀ᶠ v in 𝓝 a, v ∈ Ioo (-1:ℝ) 0 := isOpen_Ioo.mem_nhds ha
  have both := (near.and (ok.and above)).filter_mono (nhdsWithin_le_nhds : 𝓝[>] a ≤ 𝓝 a)
  obtain ⟨b,hb,inc⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp both
  refine ⟨a,b,hb,?_⟩
  intro v hv
  obtain ⟨hv',p,q⟩ := inc hv
  have decr := decreasing hk i.property.1 hv.1 hv'.2
  refine ⟨⟨hv',lt_of_not_ge ?_,lt_of_not_ge ?_⟩,?_⟩
  · exact fun g => p.not_ge ((signs ..).1.mpr g)
  · exact fun g => (decr.trans_eq r).not_ge ((signs ..).2.mpr g)
  intro j hj lt
  exact lt_of_not_ge fun g => (q j hj lt).not_ge ((signs ..).1.mpr g)

variable {S : Input → ℝ → Prop} (band : Band lo hi S)
  {T : Type} {f : T → ℝ} (dense : DenseRange f)
include band dense

theorem Window.dense_witness (i : Input) (s : Finset Input) :
    ∃ t, S i (f t) ∧ ∀ j ∈ s, i < j → ¬ S j (f t) := by
  obtain ⟨a,b,lt,good⟩ := h.isolating_interval gap i s
  obtain ⟨_,⟨t,rfl⟩,ok⟩ := (show Dense (range f) from dense).exists_between lt
  obtain ⟨p,q⟩ := good _ ok
  exact ⟨t,band.1 i _ p,fun j hj g m => (q j hj g).not_ge (band.2 _ _ m)⟩

theorem Window.dense_separates : Function.Injective (fun i => {t | S i (f t)}) := by
  have distinct (i j : Input) (lt : i < j) : {t | S i (f t)} ≠ {t | S j (f t)} := by
    obtain ⟨t,p,q⟩ := h.dense_witness gap band dense i {j}
    intro e
    exact q j (by simp) lt ((Set.ext_iff.mp e t).mp p)
  intro i j e
  rcases lt_trichotomy i j with lt|eq|gt
  · exact (distinct i j lt e).elim
  · exact eq
  exact (distinct j i gt e.symm).elim

variable (K : Type) [Field K]

theorem Window.dense_independent :
    LinearIndependent K (fun i => incidence (fun i t => S i (f t)) K i) :=
  finite_triangular_independent _ _ (h.dense_witness gap band dense)

theorem Window.dense_rank :
    Module.rank K (Submodule.span K (range fun i => incidence (fun i t => S i (f t)) K i)) = 𝔠 := by
  have li := h.dense_independent gap band dense K
  have size : #Input = 𝔠 := mk_Icc_real (by norm_num : (0:ℝ) < 1/2)
  rw [rank_span li, ← size]
  simpa using Cardinal.mk_range_eq_of_injective li.injective

omit dense in
theorem Window.rational_rank :
    Module.rank K (Submodule.span K (range fun i => incidence (fun i (q : ℚ) => S i q) K i)) = 𝔠 :=
  h.dense_rank gap band Rat.denseRange_cast K

assert_kernel_only strict_band
assert_kernel_only weak_band
assert_kernel_only Window.isolating_interval
assert_kernel_only Window.dense_witness
assert_kernel_only Window.dense_separates
assert_kernel_only Window.dense_independent
assert_kernel_only Window.dense_rank
assert_kernel_only Window.rational_rank
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut.Pentagon
