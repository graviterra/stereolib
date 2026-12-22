import TetraStereo.Engine.RingRotorSplitArcOffset
import Mathlib.Data.Fintype.Powerset

/-! # Fair sign changes even for adjacent pairs sharing an anchor -/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Spectral.Arc
open MeasureTheory ProbabilityTheory Set Filter Launch Launch.FiniteShift
open scoped Function

def sign (x : ℝ) : Bool := decide (x ≤ 0)

lemma sign_event (b : Bool) : MeasurableSet {x | sign x = b} := by
  cases b
  · simp only [sign, decide_eq_false_iff_not, not_le]
    exact measurableSet_Ioi
  · simp only [sign, decide_eq_true_eq]
    exact measurableSet_Iic

lemma sign_mass (b : Bool) : normal.real {x | sign x = b} = 1/2 := by
  cases b
  · have he : {x | sign x = false} = (Iic (0 : ℝ))ᶜ := by ext; simp [sign]
    rw [he]
    have h := measureReal_add_measureReal_compl (μ := normal) (measurableSet_Iic (a := (0 : ℝ)))
    rw [probReal_univ, show normal.real (Iic 0) = 1/2 from normalCDF_zero] at h
    linarith
  · simp only [sign, decide_eq_true_eq]
    exact normalCDF_zero

variable {n : ℕ}
def bits (w : Fin (n+1) → ℝ) (i : Fin (n+1)) := sign (w i)

lemma cylinder (b : Fin (n+1) → Bool) :
    {w | bits w = b} = Set.univ.pi (fun i => {x | sign x = b i}) := by
  ext w
  simp [funext_iff, bits, Set.mem_pi]

theorem word_mass (b : Fin (n+1) → Bool) :
    (standard (Fin (n+1))).real {w | bits w = b} = (1/2)^(n+1) := by
  rw [cylinder, measureReal_def, standard, Measure.pi_pi, ENNReal.toReal_prod]
  simp only [← measureReal_def, sign_mass, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

def changes (b : Fin (n+1) → Bool) :=
  Finset.univ.filter fun i : Fin n => b i.castSucc ≠ b i.succ

private def encode (b : Fin (n+1) → Bool) := (b 0,changes b)

private lemma inject : Function.Injective (encode (n := n)) := by
  intro x y h
  have h0 : x 0 = y 0 := congrArg Prod.fst h
  have hg : changes x = changes y := congrArg Prod.snd h
  funext i
  induction i using Fin.induction with
  | zero => exact h0
  | succ i ih =>
    have he : i ∈ changes x ↔ i ∈ changes y := by rw [hg]
    simp only [changes, Finset.mem_filter, Finset.mem_univ, true_and, ih] at he
    revert he
    cases y i.castSucc <;> cases x i.succ <;> cases y i.succ <;> decide

private def coding : (Fin (n+1) → Bool) ≃ Bool × Finset (Fin n) :=
  Equiv.ofBijective encode <| (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inject,by simp [pow_succ, mul_comm]⟩

theorem signs_code (b : Bool) (r : Finset (Fin n)) :
    {w | encode (bits w) = (b,r)} = {w | bits w = coding.symm (b,r)} := by
  ext w
  exact coding.apply_eq_iff_eq_symm_apply

def flips (w : Fin (n+1) → ℝ) := changes (bits w)

lemma flips_union (r : Finset (Fin n)) :
    {w | flips w = r} = ⋃ b : Bool, {w | encode (bits w) = (b,r)} := by
  ext w
  simp [flips, encode]

lemma flips_meas (r : Finset (Fin n)) : MeasurableSet {w | flips w = r} := by
  rw [flips_union]
  refine MeasurableSet.iUnion fun b => ?_
  rw [signs_code, cylinder]
  exact MeasurableSet.univ_pi fun i => sign_event _

theorem fair_changes (r : Finset (Fin n)) :
    (standard (Fin (n+1))).real {w | flips w = r} = (1/2)^n := by
  rw [flips_union, measureReal_iUnion_fintype]
  · simp only [signs_code, word_mass, Finset.sum_const, Finset.card_univ, Fintype.card_bool,
      nsmul_eq_mul, Nat.cast_ofNat, pow_succ]
    ring
  · intro i j h
    apply Set.disjoint_left.mpr
    intro w hi hj
    exact h (congrArg Prod.fst ((show encode (bits w) = (i,r) from hi).symm.trans hj))
  · intro b
    rw [signs_code, cylinder]
    exact MeasurableSet.univ_pi fun i => sign_event _

theorem retained_count (n k : ℕ) :
    (standard (Fin (n+1))).real {w | (flips w).card = k} = n.choose k * (1/2)^n := by
  have he : {w : Fin (n+1) → ℝ | (flips w).card = k} =
      ⋃ r : {s : Finset (Fin n) // s.card = k}, {w | flips w = r.val} := by
    ext w
    simp only [mem_setOf, mem_iUnion]
    exact ⟨fun h => ⟨⟨flips w,h⟩,rfl⟩, fun ⟨r,h⟩ => h.symm ▸ r.property⟩
  rw [he, measureReal_iUnion_fintype]
  · simp only [fair_changes, Finset.sum_const, Finset.card_univ, Fintype.card_finset_len,
      Fintype.card_fin, nsmul_eq_mul]
  · intro i j hij
    exact Set.disjoint_left.mpr fun w hi hj =>
      hij (Subtype.ext ((show flips w = i.val from hi).symm.trans hj))
  · exact fun r => flips_meas _

theorem flips_correct (n : ℕ) :
    ∀ᵐ w ∂standard (Fin (n+1)), ∀ i : Fin n,
      i ∈ flips w ↔ w i.castSucc * w i.succ < 0 := by
  haveI : NoAtoms normal := noAtoms_gaussianReal one_ne_zero
  have hn (i : Fin (n+1)) : ∀ᵐ w ∂standard (Fin (n+1)), w i ≠ 0 := by
    have h := (measurePreserving_eval (fun _ : Fin (n+1) => normal) i).quasiMeasurePreserving
    exact h.ae (show ∀ᵐ x ∂normal, x ≠ 0 by
      rw [ae_iff]; simp)
  filter_upwards [ae_all_iff.mpr hn] with w hw i
  have h := hw i.castSucc
  have h' := hw i.succ
  simp only [flips, changes, Finset.mem_filter, Finset.mem_univ, true_and, bits, sign]
  rw [mul_neg_iff]
  rcases h.lt_or_gt with hx|hx <;> rcases h'.lt_or_gt with hy|hy <;>
    simp [*] <;> grind

assert_kernel_only flips_correct
assert_kernel_only fair_changes
assert_kernel_only retained_count
end TetraStereo.Engine.RingSaddle.Spectral.Arc
