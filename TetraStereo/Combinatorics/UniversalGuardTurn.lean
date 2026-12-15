import TetraStereo.Combinatorics.UniversalGuardCube
import TetraStereo.Combinatorics.UniversalGuardPucker
import TetraStereo.Combinatorics.UniversalGuardScene

/-! # Simultaneous existence and forced pucker reversal on the cube graph -/
noncomputable section
namespace TetraStereo.Combinatorics.Universal.Guard.Bridge
open Filter Site HexagonStrip
open scoped Topology

/-- Twelve specified bonds and the bridgehead hands. The XBY angle
has no strict cutoff here. XY must be at least a unit apart. -/
def Relaxed (p : Pose) (r t : ℝ) :=
  Function.Injective p ∧ Turns p r t ∧
  ‖p B-p A‖^2 = 1 ∧ ‖p C-p D‖^2 = 1 ∧ ‖p U-p D‖^2 = 1 ∧ ‖p V'-p D‖^2 = 1

theorem near_injective : ∀ᶠ p in 𝓝 cube, Function.Injective p := by
  have h : ∀ i j, i ≠ j → ∀ᶠ p in 𝓝 cube, p i ≠ p j := by
    intro i j e
    have u : IsOpen {p : Pose | p i ≠ p j} :=
      isOpen_ne_fun (continuous_apply i) (continuous_apply j)
    exact u.mem_nhds (cube_injective.ne e)
  have good : ∀ᶠ p in 𝓝 cube, ∀ i j, i ≠ j → p i ≠ p j := by
    simp only [eventually_all]
    exact h
  exact good.mono fun _ a _ _ b => by_contra fun ne => a _ _ ne b

theorem data_relaxed {z : Input}
    (g : Data (m z) (c z) (s z) (q z) z.1 z.2)
    (small : 2*(s z)^2 < 1/50) (inj : Function.Injective (pose z)) :
    Relaxed (pose z) z.1 z.2 ∧
    (z.1^2+2*z.2*z.1 ≠ 1 → Full (pose z) z.1 z.2) := by
  have h := g.cage
  refine ⟨⟨inj,⟨h.1,?_,?_⟩,h.2⟩,g.safe inj small⟩
  · obtain ⟨l,b⟩ := hands (m z) (c z) (s z) (q z)
      (liftH (m z) (c z-s z) (q z)) (liftK (m z) (c z-s z) (q z))
      (liftH (m z) (c z-s z) (m z)) (liftK (m z) (c z-s z) (m z)) g.circle g.axis
    unfold Hands pose build
    rw [l,b]
    norm_num
  have w0 : w (pose z) = 2*(s z)^2 :=
    (junctions _ _ _ _ _ _ _ _ g.circle g.axis).2.2
  have e : ‖pose z X - pose z Y‖^2 = 2*(1-w (pose z)) := (angular h.1).2
  nlinarith [norm_nonneg (pose z X - pose z Y)]

theorem nearby {H : Pose → Prop} (h : ∀ᶠ p in 𝓝 cube, H p) :
    ∀ᶠ z in 𝓝 origin, H (pose z) ∧ Relaxed (pose z) z.1 z.2 ∧
      (z.1^2+2*z.2*z.1 ≠ 1 → Full (pose z) z.1 z.2) := by
  have cts : ContinuousAt (fun z => 2*(s z)^2) origin := continuousAt_const.mul (cs.pow 2)
  have keep := h.and near_injective
  rw [← pose0] at keep
  filter_upwards [pose_cont.eventually keep, data_near,
    cts.eventually (gt_mem_nhds (by norm_num : 2*(s origin)^2 < 1/50))] with z x g sm
  exact ⟨x.1,data_relaxed g sm x.2⟩

/-- All additional tolerances satisfied on a neighborhood of the ideal
cube can be imposed on the same witnesses, uniformly on the whole interval. -/
theorem series {H : Pose → Prop} (h : ∀ᶠ p in 𝓝 cube, H p) :
    ∀ᶠ n : ℕ in atTop, ∀ r ∈ interval n,
      (∃ p, H p ∧ Relaxed p r (tilt n)) ∧
      ((∃ p, H p ∧ Full p r (tilt n)) ↔ r ≠ exception n) ∧
      ∀ p, Relaxed p r (tilt n) →
        (W p < 0 ↔ r < exception n) ∧ (W p = 0 ↔ r = exception n) ∧
        (0 < W p ↔ exception n < r) := by
  filter_upwards [eventually_ge_atTop 20,uniform (nearby h)] with n hn all r hr
  obtain ⟨a,b,g⟩ := all r hr
  exact ⟨⟨_,a,b⟩,
    ⟨fun ⟨_,_,f⟩ => mt (exception_iff hn hr).mpr (necessary f),
      fun e => ⟨_,a,g (mt (exception_iff hn hr).mp e)⟩⟩,
    fun _ f => order hn hr f.2.1⟩

def code (n : ℕ) := instanceF (1/(n:ℚ))

theorem compiled : ∀ᶠ n : ℕ in atTop, ∀ r ∈ interval n,
    Design.possible (code n) (fun _ => r) () ↔ r ≠ exception n := by
  have h := series (H:=fun _ => True) (Eventually.of_forall fun _ => trivial)
  filter_upwards [eventually_ge_atTop 20,h] with n hn f r hr
  rw [code,possible_iff _ (interval_bounds hn hr).1]
  simpa only [true_and,tilt,Rat.cast_div,Rat.cast_natCast,Rat.cast_one] using (f r hr).2.1

theorem rational_vs_real : ∀ᶠ n : ℕ in atTop,
    (∀ q : ℚ, (q:ℝ) ∈ interval n → Design.possible (code n) (fun _ => q) ()) ∧
      ¬ ∀ r ∈ interval n, Design.possible (code n) (fun _ => r) () := by
  filter_upwards [eventually_ge_atTop 20,compiled] with n hn f
  exact ⟨fun q h => (f _ h).mpr (Ne.symm ((irrational hn).ne_rat q)),
    fun all => let h : exception n ∈ interval n := ⟨(interior hn).1.le,(interior hn).2.le⟩
               (f _ h).mp (all _ h) rfl⟩

assert_kernel_only nearby
assert_kernel_only series
assert_kernel_only compiled
assert_kernel_only rational_vs_real
end TetraStereo.Combinatorics.Universal.Guard.Bridge
