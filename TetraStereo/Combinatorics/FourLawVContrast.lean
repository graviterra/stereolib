import TetraStereo.Combinatorics.FourLawVCircle

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Closing
open Select
open scoped Classical
variable [Fact p.Prime] {x y : ZMod p → Bool} {u : (ZMod p)ˣ}

/-- A difference from the central color. The zero mode cancels. -/
def diff (x : ZMod p → Bool) (d t : Steps p) : ℂ :=
  Fintype.card (ZMod p) * (array x d t.toMul.val () - array x d 0 ())

def kernel (t : Steps p) (s : AddChar (ZMod p) ℂ) := s (-t.toMul.val) - 1

theorem difference (x : ZMod p → Bool) (d t : Steps p) :
    diff x d t = ∑ s, kernel t s * coeff (array x d) s () := by
  unfold diff kernel
  rw [mul_sub,← inversion,← inversion,← sum_sub_distrib]
  exact sum_congr rfl fun s _ => by simp [sub_mul]

def join (x : ZMod p → Bool) (M : List (Mode p)) (L : List (Steps p)) :=
  ∑ d, spectrum (array x d) M * (L.map (diff x d)).prod

theorem expand_join (x : ZMod p → Bool) (M : List (Mode p)) (t : Steps p)
    (L : List (Steps p)) :
    join x M (t::L) = ∑ s, kernel t s * join x ((s,())::M) L := by
  unfold join
  simp only [List.map_cons,List.prod_cons,difference,mul_sum,sum_mul]
  rw [sum_comm (f := fun s d => kernel t s * _)]
  exact sum_congr rfl fun d _ => sum_congr rfl fun s _ => by
    simp only [spectrum,List.map_cons,List.prod_cons]
    ring

theorem joined (t : Tie6 x y) (hx : Fixed x u) (hy : Fixed y u) (cl : Closes u)
    (M : List (Mode p)) (L : List (Steps p)) (le : M.length+L.length = 6)
    (nz : ∀ s ∈ M, s.1 ≠ 0) : join x M L = join y M L := by
  induction L generalizing M with
  | nil => simpa [join] using closed_moment t hx hy cl M le nz
  | cons a L ih =>
    rw [expand_join,expand_join]
    refine sum_congr rfl fun s _ => ?_
    by_cases h : s = 0
    · simp [h,kernel]
    rw [ih _ (by simp only [List.length_cons] at *; omega) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact h
      exact nz z hz)]

def mark (x : ZMod p → Bool) (d : Steps p) (_ : Unit) : ℂ :=
  if x d.toMul.val = x 0 then 0 else 1

omit [Fact p.Prime] in
theorem rational (x : ZMod p → Bool) : Rational (mark x) := by
  intro a i
  refine ⟨if x a.toMul.val = x 0 then 0 else 1,?_⟩
  by_cases e : x a.toMul.val = x 0 <;> simp [mark,e]

def scale (x : ZMod p → Bool) : ℂ := Fintype.card (ZMod p) * (-2 * (spin (x 0) : ℂ))

theorem normalize (x : ZMod p → Bool) (d t : Steps p) :
    diff x d t = scale x * mark x (d+t) () := by
  change (Fintype.card (ZMod p) : ℂ) * ((spin (x (0 + t.toMul.val*d.toMul.val)) : ℂ) -
    spin (x (0 + 0*d.toMul.val))) = scale x *
    (if x (d.toMul.val*t.toMul.val) = x 0 then 0 else 1)
  rw [zero_add,zero_mul,zero_add,mul_comm t.toMul.val]
  unfold scale
  cases x 0 <;> cases x (d.toMul.val*t.toMul.val) <;> norm_num [spin]

assert_kernel_only joined

end Closing
end Spectral

end Law

end
end TetraStereo.Four
