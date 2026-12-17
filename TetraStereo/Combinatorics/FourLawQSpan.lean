import TetraStereo.Combinatorics.FourLawQProfile

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Select
variable {n : ℕ} [NeZero n] {x y : ZMod n → Bool}

def Built (x : ZMod n → Bool) (f : Steps n → ℂ) :=
  ∃ c : ℂ, ∃ b : ZMod n → ℂ, ∀ d, f d = c + ∑ j, b j * profile x d j

variable {f : Steps n → ℂ}

theorem Built.scalar (c : ℂ) : Built x (fun _ => c) :=
  ⟨c,fun _ => 0,by simp⟩

theorem Built.mul (h : Built x f) (u : ℂ) : Built x (fun a => u * f a) := by
  obtain ⟨c,b,h⟩ := h
  exact ⟨u*c,fun j => u*b j,by intro d;dsimp only;rw [h,mul_add,mul_sum];simp [mul_assoc]⟩

theorem Built.sum {I : Type} [Fintype I] {F : I → Steps n → ℂ} (h : ∀ i, Built x (F i)) :
    Built x (fun d => ∑ i, F i d) := by
  unfold Built at h
  choose c b eq using h
  refine ⟨∑ i, c i,fun j => ∑ i, b i j,fun d => ?_⟩
  simp_rw [eq,sum_add_distrib,sum_mul]
  rw [sum_comm (s := univ) (t := univ) (f := fun i j => b i j * profile x d j)]

theorem column (j : ZMod n) : Built x (fun d => profile x d j) := by
  refine ⟨0,fun i => if i = j then 1 else 0,?_⟩
  simp [ite_mul]

theorem visible (s : AddChar (Steps n) ℂ) (j : ZMod n) (nz : coeff (profile x) s j ≠ 0) :
    Built x (fun d => s (-d)) := by
  have h : Built x (fun d => ∑ u, s u * profile x (d+u) j) := by
    refine Built.sum (F := fun u d => s u * profile x (d+u) j) (fun u => ?_)
    have e : (fun d => profile x (d+u) j) = fun d => profile x d (j*u.toMul.val) := by
      funext d
      rw [add_comm]
      exact congrArg Complex.ofReal (change_step x j d.toMul u.toMul)
    exact Built.mul (f := fun d => profile x (d+u) j) (by rw [e];exact column _) _
  have e := h.mul (coeff (profile x) s j)⁻¹
  simpa only [coeff_translate,mul_left_comm (coeff (profile x) s j)⁻¹,inv_mul_cancel₀ nz,mul_one] using e

theorem real_form (h : Built x f) :
    ∃ c b, ∀ d : Dir n, selector c b d x = (f (Additive.ofMul d)).re := by
  obtain ⟨c,b,h⟩ := h
  refine ⟨c.re,fun j => (b j).re,fun d => ?_⟩
  rw [h]
  simp [selector,profile,Complex.re_sum]

assert_kernel_only visible

end Select
end Spectral

end Law

end
end TetraStereo.Four
