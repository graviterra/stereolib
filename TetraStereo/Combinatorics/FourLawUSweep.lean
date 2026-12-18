import TetraStereo.Combinatorics.FourLawUPivot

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
variable {I : Type} [Fintype I] [DecidableEq I] {M : Table I}

/-- The storage function must preserve entries. It allows materializing
the Schur complement rather than nesting matrix-entry expressions. -/
def sweep (save : Table I → Table I) : List I → Table I → Bool
  | [], _ => false
  | i::L, A =>
    if 0 < A i i then true
    else if A i i = 0 then
      if ∀ j, A i j = 0 then sweep save L A else true
    else sweep save L (save (cut A i))

def Outside (L : List I) (M : Table I) := ∀ i, i ∉ L → ∀ j, M i j = 0

omit [Fintype I] [DecidableEq I] in
theorem smaller {L : List I} {i : I} (s : symmetric M)
    (h : Outside (i::L) M) (ne : M i i ≠ 0) : Outside L (cut M i) := by
  classical
  intro a ha b
  rw [cut]
  by_cases e : a = i
  · rw [e,mul_comm (M i i),mul_div_cancel_right₀ _ ne,sub_self]
  have z := h a (by simp [e,ha])
  rw [z,s i a,z,zero_mul,zero_div,sub_zero]

theorem sweep_iff (save : Table I → Table I) (ok : ∀ A, save A = A)
    (L : List I) (s : symmetric M) (h : Outside L M) :
    sweep save L M = true ↔ hasPositive M := by
  induction L generalizing M with
  | nil =>
    have e (i j) := h i (by simp) j
    simp [sweep,hasPositive,form,row,e]
  | cons i L ih =>
    rw [sweep]
    split
    · next g =>
      exact iff_of_true rfl ⟨unit i,by rw [diag];exact_mod_cast g⟩
    · next le =>
      split
      · next z =>
        split
        · next vanish =>
          apply ih s
          intro a ha
          by_cases g : a = i
          · exact g.symm ▸ vanish
          exact h a (by simp [ha,g])
        · next live =>
          push Not at live
          obtain ⟨j,ne⟩ := live
          exact iff_of_true rfl (flat s i z j ne)
      · next ne =>
        rw [ok,ih (cut_symm s i) (smaller s h ne),← pivot s i (lt_of_le_of_ne (not_lt.mp le) ne)]

assert_kernel_only sweep_iff

end Resolve
end Anchor
end Spectral

end Law

end
end TetraStereo.Four
