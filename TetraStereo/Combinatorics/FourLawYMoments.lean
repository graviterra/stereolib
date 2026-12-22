import TetraStereo.Combinatorics.FourLawYDecagon

namespace TetraStereo.Four.Law.Spectral.Anchor.Resolve.Seven
open Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000


namespace Decagon
variable {p : ℕ} [Fact p.Prime] {t : ZMod p}
set_option maxHeartbeats 4000000

def central (j : ℕ) (x : Word p) :=
  ∑ i ∈ ones x, (5*i - ∑ l ∈ ones x, l)^j

theorem covariant {x y : Word p} (a : ZMod p) (u : (ZMod p)ˣ) (e : x = step a u y)
    (cx : (ones x).card = 5) (j : ℕ) : central j y = u.val^j * central j x := by
  have change (g : ZMod p → ZMod p) :
      ∑ i ∈ ones y, g i = ∑ i ∈ ones x, g (a+i*u.val) := by
    subst x
    simp only [ones,sum_filter]
    exact (Equiv.sum_comp (gridPerm a u) (fun i => if y i then g i else 0)).symm
  have m : ∑ i ∈ ones y, i = 5*a + (∑ i ∈ ones x, i)*u.val := by
    rw [change (fun i => i), sum_add_distrib,sum_const,cx,nsmul_eq_mul,← sum_mul]
    norm_num
  unfold central
  rw [m,change,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_pow]
  congr 1
  ring

theorem support (t z : ZMod p) : ones (shape t z) = {0,1,t,b t,z} := by
  ext i
  simp [ones,shape,put,dark]

theorem sizes (h : Eq10 t) :
    (ones (left t)).card = 5 ∧ (ones (right t)).card = 5 := by
  obtain ⟨h02,h03,h04,h05,h12,h13,h14,h15,h23,h24,h25,h34,h35⟩ := separate h
  unfold left right
  rw [support,support]
  constructor <;>
    simp [h02,h03,h04,h05,h12,h13,h14,h15,h23,h24,h25,h34,h35]

private theorem formula {z : ZMod p} (h : Eq10 t) (hz : z = c t ∨ z = d t)
    (j : ℕ) : central j (shape t z) =
    let m := 1+t+b t+z
    (-m)^j + (5-m)^j + (5*t-m)^j + (5*b t-m)^j + (5*z-m)^j := by
  obtain ⟨h02,h03,h04,h05,h12,h13,h14,h15,h23,h24,h25,h34,h35⟩ := separate h
  unfold central
  rw [support]
  rcases hz with rfl|rfl
  · simp [h02,h03,h04,h12,h13,h14,h23,h24,h34]; ring
  · simp [h02,h03,h05,h12,h13,h15,h23,h25,h35]; ring

def golden (t : ZMod p) := t^3-t^2

theorem moments (h : Eq10 t) :
    central 2 (left t) = 20*golden t-10 ∧ central 4 (left t) = -500*golden t-50 ∧
    central 2 (right t) = -30*golden t-10 ∧ central 4 (right t) = 850*golden t+400 := by
  unfold left right
  rw [formula h (.inl rfl),formula h (.inl rfl),formula h (.inr rfl),formula h (.inr rfl)]
  unfold Eq10 at h
  simp only [b,c,d,golden]
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination (30*t^2 + 30)*h
  · linear_combination (210*t^8 - 210*t^7 + 1130*t^6 - 350*t^5 + 1060*t^4 -
      350*t^3 - 30*t^2 - 470*t + 310)*h
  · linear_combination (20*t^2 - 30*t + 40)*h
  · linear_combination (260*t^8 - 1040*t^7 + 2290*t^6 - 3630*t^5 + 4590*t^4 -
      4610*t^3 + 3360*t^2 - 1170*t - 190)*h

assert_kernel_only covariant
assert_kernel_only moments

end Decagon

end
end TetraStereo.Four.Law.Spectral.Anchor.Resolve.Seven
