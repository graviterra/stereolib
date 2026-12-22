import TetraStereo.Engine.RingRotorSplitWidthPhysicalJoint
import Mathlib.Topology.Order.IsLUB

/-! # Scalar storage oscillations are measurable even when schedules vary -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width
open Split Split.Storage

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {S : Ω → Schedule ι}

structure BorelClock (S : Ω → Schedule ι) : Prop where
  a : ∀ n, Measurable (fun ω => (S ω).a n)
  b : ∀ n, Measurable (fun ω => (S ω).b n)
  before : ∀ n q i, Measurable (fun ω => (S ω).before n q i)
  after : ∀ n q i, Measurable (fun ω => (S ω).after n q i)

omit [Fintype ι] in
lemma BorelClock.term_meas (h : BorelClock S) (n : ℕ) (q : ι → ℝ) :
    Measurable (fun ω => term (S ω) n q) := by
  have ht (m : ℕ) : Measurable (fun ω => scale (S ω) m) :=
    Finset.measurable_fun_prod _ fun j _ => ((h.a (j+1)).div (h.b j)).neg
  refine measurable_pi_lambda _ fun i => Measurable.div ?_ (ht (n+1))
  exact ((measurable_const.add ((h.a (n+1)).div (h.b n))).mul measurable_const).add
    ((h.a (n+1)).mul ((h.after n q i).add (h.before (n+1) q i)))

variable (D : Device ι) (H : ∀ ω, CompactSteps (S ω))

abbrev SameCell (n : ℕ) := {p : (ι → ℝ) × (ι → ℝ) //
  ∃ r, p.1 ∈ D.cell n r ∧ p.2 ∈ D.cell n r}

theorem oscillation_meas (h : BorelClock S) (n : ℕ) :
    Measurable (fun ω => D.oscillation (H ω) n) := by
  obtain ⟨s,hs,hd⟩ := TopologicalSpace.exists_countable_dense (SameCell D n)
  letI : Countable s := hs.to_subtype
  let F (ω : Ω) (p : SameCell D n) :=
    ‖term (S ω) n p.val.1 - term (S ω) n p.val.2‖
  have hc (ω) : Continuous (F ω) := by
    have hl : LipschitzWith ⟨(H ω).hi,(H ω).hhi.le⟩ (frame (S ω) n) :=
      LipschitzWith.of_dist_le_mul fun u v => by
        rw [dist_eq_norm,dist_eq_norm]
        exact (H ω).lip n _ _
    have ht : Continuous (term (S ω) n) := continuous_pi fun i =>
      ((continuous_apply i).comp hl.continuous).div_const _
    exact ((ht.comp continuous_subtype_val.fst).sub
      (ht.comp continuous_subtype_val.snd)).norm
  have he (ω) : D.oscillation (H ω) n = ⨆ p : s, F ω p := by
    rw [hd.ciSup' (hc ω),← sSup_range,Device.oscillation]
    apply congrArg sSup
    ext y
    constructor
    · rintro ⟨_,⟨r,a,b,ha,hb,rfl⟩,rfl⟩
      exact ⟨⟨(a,b),r,ha,hb⟩,rfl⟩
    · rintro ⟨⟨⟨a,b⟩,r,ha,hb⟩,rfl⟩
      exact ⟨_,⟨r,a,b,ha,hb,rfl⟩,rfl⟩
  simp_rw [he]
  exact Measurable.iSup fun p : s =>
    ((h.term_meas n p.val.val.1).sub (h.term_meas n p.val.val.2)).norm

assert_kernel_only oscillation_meas

end TetraStereo.Engine.RingSaddle.Width
