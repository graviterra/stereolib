import TetraStereo.Combinatorics.FourLawRUMixed
import TetraStereo.Combinatorics.FourLawZMirror

/-! Pair alignment supplies the hypotheses for moment completion. -/
namespace TetraStereo.Four.Completion
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
open Law Law.Spectral Law.Spectral.Select Law.Spectral.Multiplier
variable {p : ℕ} [Fact p.Prime] {x y : ZMod p → Bool}

theorem hits_moment (x : ZMod p → Bool) (i : ℕ) :
    U (ones x) i 0 = ∑ t, (Multiplier.hits x t : ZMod p) * t^(2*i) := by
  simp only [U,ones,sum_product,pow_zero,mul_one,sum_filter,Multiplier.hits,Int.cast_sum,
    Int.cast_mul,sum_mul]
  rw [sum_comm (f := fun t a => (Multiplier.bits x a : ZMod p) * (Multiplier.bits x (a-t) : ZMod p) * t^(2*i))]
  apply sum_congr rfl
  intro a _
  rw [← Equiv.sum_comp (Equiv.subLeft a)]
  simp only [Equiv.subLeft_apply,sub_sub_cancel,Multiplier.bits,bundle_at]
  cases h : x a <;> simp

theorem aligned_of_hits (e : Multiplier.hits x = Multiplier.hits y) : Aligned x y := by
  intro i
  rw [hits_moment,hits_moment,e]

theorem normalize_profile (tie : Tie6 x y) (d : Steps p)
    (same : ∀ j, profile x 0 j = profile y d j) :
    Tie6 x (step 0 d.toMul y) ∧ Aligned x (step 0 d.toMul y) := by
  have w := tie.same.trans (wt_step y 0 d.toMul).symm
  refine ⟨⟨w,tie.ub,tie.eq.trans (view_eq (has_view.mpr ⟨0,d.toMul,Or.inl rfl⟩) 6).symm⟩,
    aligned_of_hits (MirrorBits.equal_hits w ?_)⟩
  intro j
  have h : trans [0,j] (step 0 1 x) = trans [0,j] (step 0 d.toMul y) :=
    (shift_feature [0,j] 1 false 0 x).trans ((Complex.ofReal_injective (same j)).trans
    (shift_feature [0,j] d.toMul false 0 y).symm)
  simpa only [show step 0 1 x = x by funext a; simp [step]] using h

theorem paired_block {I J : Type} {r : ℕ} {left right : Bool} {i : I → ℕ} {j : J → ℕ}
    (tie : Tie6 x y) (shift : ∃ d, profile y = fun u => profile x (d+u)) (hr : 0 < r)
    (hl : left = true → ∀ a, U (ones x) (i a) 0 = 0)
    (hv : right = true → ∀ b, U (ones x) (j b) 0 = 0)
    (all : ∀ a b, Known (window r left right) (block (ones x) r i j)
      (fun a b => Visible x r (i a) (j b)) a b) :
    ∃ u : (ZMod p)ˣ, Aligned x (step 0 u y) ∧
      block (ones x) r i j = block (ones (step 0 u y)) r i j := by
  obtain ⟨d,e⟩ := shift
  obtain ⟨t,h⟩ := normalize_profile tie (-d) (by intro a; simp [e])
  exact ⟨(-d).toMul,h,block_complete t h hr hl hv all⟩

assert_kernel_only hits_moment
assert_kernel_only normalize_profile
assert_kernel_only paired_block
#print axioms paired_block
end
end TetraStereo.Four.Completion
