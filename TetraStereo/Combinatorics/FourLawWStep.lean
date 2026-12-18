import TetraStereo.Combinatorics.FourLawWKernel

namespace TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost
open Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {n p : ℕ} [NeZero n] {x b : Word n} {f g : Scalar n} {t : ℝ}

def scoreAt (x b : Word n) (f : Scalar n) : ℝ :=
  ∑ z ∈ blocks x, margin b f z

def weight (b : Word n) (t : ℝ) (z : Word n) : ℝ := 1 + t*(1 - missing b z)

def rate (x b : Word n) (t : ℝ) (f : Scalar n) : ℝ :=
  ∑ z ∈ blocks x, weight b t z * f z ^ 2

def advance (K : Projector x) (b : Word n) (t : ℝ) (f : Scalar n) : Scalar n :=
  fun a => ∑ z ∈ blocks x, (weight b t z * f z) * K.P z a

def Safe (x b : Word n) (t : ℝ) := ∀ z ∈ blocks x, 0 ≤ weight b t z

theorem safe_step (hb : b ∈ blocks x) (ht : 0 ≤ t) (ok : t * (wt x - 2) ≤ 1) :
    Safe x b t := by
  intro z hz
  have m := bound (blocks_spec.mp hb).2 (blocks_spec.mp hz).2
  rw [block_wt hb] at m
  unfold weight
  nlinarith

theorem safe_choice (hb : b ∈ blocks x) : ∃ t : ℝ, 0 < t ∧ Safe x b t := by
  have a : 0 < wt x + 1 := by rw [wt_card]; positivity
  exact ⟨_,one_div_pos.mpr a,safe_step hb (one_div_pos.mpr a).le
    (by rw [one_div,inv_mul_le_iff₀ a];linarith)⟩

theorem rate_eq (x b : Word n) (t : ℝ) (f : Scalar n) :
    rate x b t f = mass x f + t * scoreAt x b f := by
  unfold rate scoreAt mass
  rw [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by unfold weight margin;ring

theorem at_target (hb : b ∈ blocks x) (f : Scalar n) : scoreAt x b f ≤ f b ^ 2 := by
  rw [scoreAt,← add_sum_erase _ _ hb,margin,missing_self,sub_zero,mul_one]
  refine add_le_of_nonpos_right (sum_nonpos fun z hz => ?_)
  obtain ⟨ne,h⟩ := mem_erase.mp hz
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
    (sub_nonpos.mpr (apart ((block_wt hb).trans (block_wt h).symm) ne.symm))

variable (K : Projector x)

theorem stays (b : Word n) (t : ℝ) (f : Scalar n) :
    Order raw 2 (advance K b t f) :=
  Order.sum' _ (f := fun z a => (weight b t z * f z) * K.P z a)
    (fun z => (Order.const _).mul (K.cost z))

theorem paired (b : Word n) (t : ℝ) (f : Scalar n) (o : Order raw 2 g) :
    dot x (advance K b t f) g = ∑ z ∈ blocks x, weight b t z * f z * g z := by
  simp only [dot,advance,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun z hz => ?_
  simp_rw [mul_assoc,← mul_sum]
  rw [show ∑ a ∈ blocks x, K.P z a * g a = g z from K.rep z hz g o]

theorem mixed (b : Word n) (t : ℝ) (of' : Order raw 2 f) (og : Order raw 2 g) :
    dot x (advance K b t f) g = dot x f (advance K b t g) := by
  rw [paired K b t f og,swap x f,paired K b t g of']
  exact sum_congr rfl fun _ _ => by ring

theorem on_diag (b : Word n) (t : ℝ) (of' : Order raw 2 f) :
    dot x (advance K b t f) f = rate x b t f := by
  rw [paired K b t f of']
  simp only [rate,sq,mul_assoc]

assert_kernel_only paired
assert_kernel_only mixed

end
end TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost
