import TetraStereo.Engine.RingRotorSplitBiasNewRLocation
import TetraStereo.Engine.RingRotorSplitCaptureExhaustive

/-! # Certified retained coordinates list precisely the rescaled interior zeros -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Vary.Anchor
open Profile.Block Spectral Response.Clock Wiener
open Launch.FiniteShift (standard)
open Launch (Bath)
variable {S : ℕ → ℕ → ℝ} {L : ℕ → ℝ} {f : ℝ → ℝ} {N : ℕ → Option ℕ}
  {v α b d : ℝ} (ha : 0 < α) (hn : ∀ n, covers 1 (N n))
  {k : ℕ} {a : Fin (k+1) → ℝ}

open TopologicalSpace
local instance posMeasRVerify : MeasurableSpace C(ℝ,ℝ) := borel _
local instance posBorelRVerify : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

variable {x : ℝ} {p : Packet} {g : C(ℝ,ℝ)}

theorem retained_positions (hx : 0 < x) (hp : valid b d a)
    (h : realizes g b d a x (disagreements a x g)) :
    Set.BijOn (position x⁻¹ p (displayed a x (atScale k x p) g))
      {i | (displayed a x (atScale k x p) g i).2.1 = 1}
      {t | t ∈ Ioo b d ∧ g (t*x) = 0} := by
  let D := disagreements a x g
  have hd (i) : i ∈ D ↔ g (leftProbes a x i) * g (rightProbes a x i) < 0 :=
    Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  have he : {i | (displayed a x (atScale k x p) g i).2.1 = 1} = (D : Set (Fin k)) := by
    ext i
    rw [Finset.mem_coe,hd]
    simp only [mem_setOf_eq,displayed]
    split <;> rename_i hz <;> simp [hz]
  rw [he]
  obtain ⟨z,hz,hi,hu⟩ := h
  have hs (i) (h : i ∈ D) : position x⁻¹ p (displayed a x (atScale k x p) g) i = z i/x := by
    rw [displayed_position p a hx g i,if_pos ((hd i).mp h),
      select_first (hp.probes hx) hz hu i h]
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have hl := (hp.probes hx).inside i (hz i hi).1
    rw [hs i hi]
    exact ⟨⟨(lt_div_iff₀ hx).mpr hl.1,(div_lt_iff₀ hx).mpr hl.2⟩,
      by rw [div_mul_cancel₀ _ hx.ne']; exact (hz i hi).2⟩
  · intro i h j h' hij
    rw [hs i h,hs j h'] at hij
    exact hi h h' ((div_left_inj' hx.ne').mp hij)
  · rintro t ⟨⟨hl,hr⟩,ht⟩
    obtain ⟨i,hi,he⟩ := hu (t*x)
      ⟨mul_lt_mul_of_pos_right hl hx,mul_lt_mul_of_pos_right hr hx⟩ ht
    exact ⟨i,hi,by rw [hs i hi,he,mul_div_cancel_right₀ _ hx.ne']⟩

assert_kernel_only retained_positions
end TetraStereo.Engine.RingSaddle.Vary.Anchor
