import TetraStereo.Engine.RingRotorSplitStorageEarned

/-! # One of two bounded changes to a Gaussian coordinate reaches a grid interior -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

namespace Device
variable {ι : Type*} {S : Schedule ι}

lemma close_grid {a w x : ℝ} (hw : 0 < w) :
    ∃ b : Bool, |x + (if b then w else 0) -
        nearest a w (x + (if b then w else 0))| ≤ w/2 := by
  let k := ⌊(x-a)/(2*w)+1/2⌋
  have hl : (k:ℝ)-1/2 ≤ (x-a)/(2*w) :=
    sub_le_iff_le_add.mpr (Int.floor_le _)
  have hu : (x-a)/(2*w) < (k:ℝ)+1/2 := by
    have h : (x-a)/(2*w)+1/2 < (k:ℝ)+1 := Int.lt_floor_add_one _
    linarith
  have hh := (le_div_iff₀ (by positivity : 0 < 2*w)).mp hl
  have hh' := (div_lt_iff₀ (by positivity : 0 < 2*w)).mp hu
  by_cases hg : |x - lattice a w k| ≤ w/2
  · exact ⟨false,by simpa only [Bool.false_eq_true,if_false,add_zero] using
      (show |x - nearest a w x| ≤ w/2 from hg)⟩
  refine ⟨true,?_⟩
  simp only [if_true]
  have he : ∃ j, |x+w - lattice a w j| ≤ w/2 := by
    unfold lattice at hg ⊢
    rcases not_and_or.mp (mt abs_le.mpr hg) with h|h
    · exact ⟨k,abs_le.mpr ⟨by linarith,by linarith⟩⟩
    · refine ⟨k+1,?_⟩
      push_cast
      exact abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨j,hj⟩ := he
  rwa [nearest_of_inner hw (hj.trans_lt (half_lt_self hw))]

def gridEvent (D : Device ι) (S : Schedule ι) (u : Phase ι) (n : ℕ) :=
  {x : Kicks ι | ∀ i, |S.positions u x n i -
    nearest (D.origin n i) (D.radius n) (S.positions u x n i)| ≤ D.radius n / 2}

lemma grid_meas [Fintype ι] (D : Device ι) (hm : S.Regular) (u : Phase ι) (n : ℕ) :
    MeasurableSet (D.gridEvent S u n) := by
  rw [gridEvent,setOf_forall]
  apply MeasurableSet.iInter
  intro i
  have hp : Measurable (fun w => S.positions u w n i) :=
    (measurable_pi_apply i).comp ((measurable_pi_apply n).comp (S.measurable_positions u hm))
  exact measurableSet_le (hp.sub ((nearest_meas _ _).comp hp)).abs measurable_const

def bump (D : Device ι) (S : Schedule ι) (n : ℕ) (b : ι → Bool) (t : ι × ℕ) :=
  if t.2 = n ∧ b t.1 then D.radius n / (S.b n * S.noise t.1 n) else 0

theorem position_bump (D : Device ι) (S : Schedule ι) (u : Phase ι) (n : ℕ)
    (b : ι → Bool) (x : Kicks ι) (i : ι) :
    S.positions u (D.bump S n b + x) n i =
      S.positions u x n i + (if b i then D.radius n else 0) := by
  have he := Storage.causal S u x (D.bump S n b + x) n (fun _ j hj => by simp [bump,hj.ne])
  have hb := S.hb n
  have hn := S.hn i n
  simp only [Schedule.positions,Schedule.orbit,he,Schedule.step,Pi.add_apply,bump,true_and]
  split <;> field_simp <;> ring

theorem reach_grid (D : Device ι) (S : Schedule ι) (u : Phase ι) (n : ℕ)
    (hw : 0 < D.radius n) (x : Kicks ι) :
    ∃ b, D.bump S n b + x ∈ D.gridEvent S u n := by
  choose b hb using fun i =>
    close_grid (a := D.origin n i) (x := S.positions u x n i) hw
  refine ⟨b,fun i => ?_⟩
  rw [position_bump]
  exact hb i

assert_kernel_only close_grid
assert_kernel_only reach_grid
end Device
end TetraStereo.Engine.RingSaddle.Split.Storage
