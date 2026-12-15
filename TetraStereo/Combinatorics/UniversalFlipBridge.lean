import TetraStereo.Combinatorics.UniversalFlipCut
import TetraStereo.Combinatorics.UniversalFlipLiftGram
import Mathlib.Analysis.Matrix.Order

/-!
# Balanced distance forms, anchored Gram matrices and handedness
-/

namespace TetraStereo.Combinatorics.Universal.Flip
open HexagonStrip UniversalStereo UniversalStereo.Shape Matrix

noncomputable section

abbrev Table := Fin 4 → Fin 4 → ℝ
abbrev Pose := Fin 4 → V

def Clean (s : Table) : Prop := (∀ i j, s i j = s j i) ∧ ∀ i, s i i = 0

def lengths (p : Pose) : Table := fun i j => ‖p i-p j‖^2

def orient (p : Pose) : ℝ := volumeAt 0 p 1 2 3

theorem lengths_clean (p : Pose) : Clean (lengths p) :=
  ⟨fun i j => by rw [lengths,lengths,norm_sub_rev],fun i => by simp [lengths]⟩

theorem clean_cut {lo hi : Table} (l : Clean lo) (h : Clean hi) (c : Fin 4 → Bool) :
    Clean (cut lo hi c) := by
  constructor
  · intro i j
    by_cases e : c i = c j
    · simp [cut,e,h.1 i j]
    simp [cut,e,Ne.symm e,l.1 i j]
  intro i
  simp [cut,h.2]

theorem herm {s : Table} (h : Clean s) : (gramOf s).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp [gramOf,h.1 j.succ i.succ,add_comm]

private def extend (x : Fin 3 → ℝ) : Fin 4 → ℝ := Fin.cons (-∑ i, x i) x

private theorem extend_sum (x : Fin 3 → ℝ) : ∑ i, extend x i = 0 := by
  rw [Fin.sum_univ_succ]
  simp [extend]

private theorem extend_recover {v : Fin 4 → ℝ} (hv : ∑ i, v i = 0) :
    extend (fun i => v i.succ) = v := by
  rw [Fin.sum_univ_succ] at hv
  funext i
  cases i using Fin.cases
  · simp only [extend,Fin.cons_zero]
    linarith only [hv]
  simp [extend]

private theorem extend_inj (x : Fin 3 → ℝ) : extend x = 0 ↔ x = 0 := by
  constructor
  · exact fun h => funext fun i => by simpa [extend] using congrFun h i.succ
  rintro rfl
  funext i
  cases i using Fin.cases <;> simp [extend]

set_option maxHeartbeats 800000 in
private theorem identity {s : Table} (h : Clean s) (x : Fin 3 → ℝ) :
    form s (extend x) = 2 * (star x ⬝ᵥ ((gramOf s) *ᵥ x)) := by
  simp [form,extend,gramOf,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,h.2,
    h.1 1 0,h.1 2 0,h.1 3 0,h.1 2 1,h.1 3 1,h.1 3 2]
  ring

theorem pd_iff {s : Table} (h : Clean s) : PD s ↔ (gramOf s).PosDef := by
  constructor
  · intro d
    apply Matrix.PosDef.of_dotProduct_mulVec_pos (herm h)
    intro x ne
    have q := d _ (extend_sum x) (mt (extend_inj x).mp ne)
    rw [identity h] at q
    linarith only [q]
  intro d v ev ne
  have e := extend_recover ev
  rw [← e, identity h]
  exact mul_pos zero_lt_two (d.dotProduct_mulVec_pos (fun hz =>
    ne (e.symm.trans ((extend_inj _).mpr hz))))

theorem psd_iff {s : Table} (h : Clean s) : PSD s ↔ (gramOf s).PosSemidef := by
  constructor
  · intro d
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨herm h,fun x => ?_⟩
    have q := d _ (extend_sum x)
    rw [identity h] at q
    linarith only [q]
  intro d v ev
  rw [← extend_recover ev, identity h]
  exact mul_nonneg zero_le_two ((Matrix.posSemidef_iff_dotProduct_mulVec.mp d).2 _)

theorem lengths_psd (p : Pose) : PSD (lengths p) :=
  (psd_iff (lengths_clean p)).mpr (gramOf_psd p)

theorem lengths_pd (p : Pose) : PD (lengths p) ↔ orient p ≠ 0 := by
  rw [pd_iff (lengths_clean p)]
  unfold lengths
  rw [(gramOf_psd p).posDef_iff_isUnit,
    Matrix.isUnit_iff_isUnit_det,gramOf_det,isUnit_iff_ne_zero]
  simp [orient]

assert_kernel_only pd_iff
assert_kernel_only psd_iff
assert_kernel_only lengths_psd
assert_kernel_only lengths_pd

end
end TetraStereo.Combinatorics.Universal.Flip
