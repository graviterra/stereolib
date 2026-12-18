import TetraStereo.Combinatorics.FourLawUAverage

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
variable [Fact p.Prime] {v : Word p}

theorem other_site (v : Word p) (a d : ZMod p) (h : d ≠ 0) :
    ∑ u : Dir p, raw (a + d*u.val) v = wt v - raw a v := by
  have e : ∑ t : ZMod p, raw (a+d*t) v = wt v :=
    Equiv.sum_comp ((Units.mk0 d h).mulLeft.trans (Equiv.addLeft a)) (fun i => raw i v)
  rw [Fintype.sum_eq_add_sum_subtype_ne _ 0,mul_zero,add_zero] at e
  have b := Equiv.sum_comp unitsEquivNeZero
    (fun t : {t : ZMod p // t ≠ 0} => raw (a+d*t.val) v)
  exact b.trans (by linarith)

omit [Fact p.Prime] in
theorem square_raw (z : Word p) (a : ZMod p) : raw a z * raw a z = raw a z := by
  cases e : z a <;> simp [raw,e]

theorem pair (v : Word p) (i j : ZMod p) (ne : j ≠ i) :
    ∑ m, raw i (place v m) * raw j (place v m) = wt v * (wt v - 1) := by
  have e (d : Dir p) :
      ∑ a, raw i (place v (d,a)) * raw j (place v (d,a)) =
        ∑ a, raw a v * raw (a+(j-i)*d.val) v := by
    conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight (i*d.val))]
    refine sum_congr rfl fun a _ => ?_
    change raw (a+i*d.val) v * raw (a+j*d.val) v =
      raw (a+i*d.val) v * raw (a+i*d.val+(j-i)*d.val) v
    rw [show a+i*d.val+(j-i)*d.val=a+j*d.val by ring]
  rw [Fintype.sum_prod_type]
  simp_rw [e]
  rw [sum_comm]
  simp_rw [← mul_sum,fun a => other_site v a (j-i) (sub_ne_zero.mpr ne),
    mul_sub,square_raw,sum_sub_distrib,← sum_mul]
  rw [← wt]
  ring

assert_kernel_only pair

end Resolve
end Anchor
end Spectral

end Law

end
end TetraStereo.Four
