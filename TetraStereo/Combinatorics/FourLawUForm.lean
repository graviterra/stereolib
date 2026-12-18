import TetraStereo.Combinatorics.FourLawUBudget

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
variable {I : Type} [Fintype I] [DecidableEq I]
abbrev Table (I : Type) := I → I → ℚ
variable {M : Table I}

def symmetric (M : Table I) := ∀ i j, M i j = M j i

def row (M : Table I) (i : I) (v : I → ℝ) := ∑ j, (M i j:ℝ) * v j

def form (M : Table I) (v : I → ℝ) := ∑ i, v i * row M i v

def hasPositive (M : Table I) := ∃ v, 0 < form M v

def unit (i : I) (j : I) : ℝ := if i=j then 1 else 0

def bump (v : I → ℝ) (i : I) (t : ℝ) (j : I) := v j + t * unit i j

theorem change_form (s : symmetric M) (v : I → ℝ) (i : I) (t : ℝ) :
    form M (bump v i t) = form M v + 2*t*row M i v + t^2*(M i i:ℝ) := by
  have a (j) : row M j (bump v i t) = row M j v + t*(M i j:ℝ) := by
    simp [row,bump,unit,mul_add,sum_add_distrib,s j i]
    ring
  have e (j) : bump v i t j * row M j (bump v i t) =
      v j * row M j v + t * ((M i j:ℝ)*v j) +
      if i=j then t * row M i v + t^2*(M i i:ℝ) else 0 := by
    rw [a,bump,unit]
    by_cases h : i = j
    · subst j;simp;ring
    simp [h];ring
  unfold form
  simp only [e,sum_add_distrib,sum_ite_eq,mem_univ,if_true,← mul_sum]
  unfold row
  ring

theorem diag (M : Table I) (i : I) : form M (unit i) = (M i i:ℝ) := by
  simp [form,unit,row]

theorem flat (s : symmetric M) (i : I) (z : M i i = 0) (j : I) (ne : M i j ≠ 0) :
    hasPositive M := by
  have h : (M i j:ℝ) ≠ 0 := by exact_mod_cast ne
  let t := (1 - (M j j:ℝ)) / (2*(M i j:ℝ))
  refine ⟨bump (unit j) i t,?_⟩
  rw [change_form s,diag,z,show row M i (unit j) = (M i j:ℝ) by simp [row,unit]]
  have e : 2*t*(M i j:ℝ) = 1 - (M j j:ℝ) := by
    unfold t
    field_simp
  rw [e]
  norm_num

assert_kernel_only flat

end Resolve
end Anchor
end Spectral

end Law

end
end TetraStereo.Four
