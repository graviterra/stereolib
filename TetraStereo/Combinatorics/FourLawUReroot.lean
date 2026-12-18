import TetraStereo.Combinatorics.FourLawUCriterion

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Anchor
namespace Resolve
open Select
open scoped Classical
variable {n k : ℕ} [NeZero n] {x y : ZMod n → Bool} {f : Scalar n}
variable {r : ℕ} {F : Fin r → Scalar n}
variable {b z : Word n}
def poly (a d c : ℝ) (t : ℝ) := a*t^2+d*t+c

def fit (a d c : ℝ) (b : Word n) : Scalar n := fun z => poly a d c (missing b z)

theorem fit_order (a d c : ℝ) (b : Word n) : Order raw 2 (fit a d c b) := by
  have o := missing_cost b
  simp only [show fit a d c b = fun z => a * missing b z ^ 2 + d*missing b z + c from rfl,sq]
  exact (((Order.const _).mul (o.mul o)).add
    (((Order.const _).mul o).raise (by decide))).add ((Order.const _).raise (by decide))

def meet (b z : Word n) : ℝ := ∑ i, raw i b * raw i z

theorem distance_meet (b z : Word n) : missing b z = wt b - meet b z := by
  rw [expand_missing,sum_sub_distrib,wt,meet]

theorem shift_meet (b z : Word n) (i : ZMod n) :
    meet (step i 1 b) (step i 1 z) = meet b z :=
  Equiv.sum_comp (gridPerm i 1) (fun j => raw j b * raw j z)

theorem shift_distance (b z : Word n) (i : ZMod n) :
    missing (step i 1 b) (step i 1 z) = missing b z := by
  rw [distance_meet,distance_meet,shift_meet]
  exact congrArg (· - meet b z) (wt_step b i 1)

theorem reroot (x : Word n) (i : ZMod n) (f : Scalar n) :
    total (fun z => f (step i 1 z)) x = total f x := by
  unfold total
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun d _ => ?_
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight (i*d.val))]
  refine sum_congr rfl fun j _ => ?_
  apply congrArg f
  funext a
  change x (j+(i+a*1)*d.val) = x (j+i*d.val+a*d.val)
  rw [mul_one,add_mul,add_assoc]

theorem at_mark (bad : ¬ Wins x) (i : ZMod n) (hi : x i = true) (a d c : ℝ) :
    total (fun z => raw i z * margin x (fit a d c x) z) x ≤ 0 := by
  let b := step i 1 x
  have hb : b ∈ blocks x :=
    blocks_spec.mpr ⟨⟨(1,i),rfl⟩,by simp [b,step,hi]⟩
  have h : ∑ z ∈ blocks x, margin b (fit a d c b) z ≤ 0 :=
    le_of_not_gt (fun e => bad ⟨b,hb,_,fit_order a d c b,e⟩)
  have e := mul_nonpos_of_nonneg_of_nonpos (multiplicity x).le h
  rw [← rooted,← reroot x i] at e
  have j (z : Word n) : raw 0 (step i 1 z) = raw i z := by simp [step,raw]
  simpa only [j,margin,fit,b,shift_distance] using e

assert_kernel_only at_mark

end Resolve
end Anchor
end Spectral

end Law

end
end TetraStereo.Four
