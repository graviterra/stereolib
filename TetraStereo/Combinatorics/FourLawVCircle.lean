import TetraStereo.Combinatorics.FourLawVMoment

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

def array (x : ZMod p → Bool) (d : Steps p) := signs (step 0 d.toMul x)

theorem measured (t : Tie6 x y) (M : List (AddChar (ZMod p) ℂ × Unit))
    (le : M.length ≤ 6) (hz : modes M = 0) :
    ∑ d, spectrum (array x d) M = ∑ d, spectrum (array y d) M := by
  refine moment (k := 6) ?_ M le hz
  intro L hl
  let i : Channel p 6 := ⟨L.map Prod.fst,by simpa using hl⟩
  have e := light_deck (a := 6) (b := 1) (by decide) (by decide)
    t.same t.ub t.eq [(0,i)] (by simp)
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,add_zero] at e
  simp only [array,signs_sum]
  exact e

def Fixed (x : ZMod p → Bool) (u : (ZMod p)ˣ) := ∀ i, x (i * u.val) = x i
abbrev Mode (p : ℕ) := AddChar (ZMod p) ℂ × Unit

def Move (u : (ZMod p)ˣ) (s t : Mode p) :=
  ∃ j : ℕ, ∀ i, t.1 i = s.1 (i * u.val ^ j)

/-- Every tuple of six nonzero modes can be made zero-sum by
independent powers of a single multiplier. -/
def Closes (u : (ZMod p)ˣ) := ∀ M : List (Mode p), M.length = 6 →
  (∀ s ∈ M, s.1 ≠ 0) → ∃ L, List.Forall₂ (Move u) M L ∧ modes L = 0

theorem move (h : Fixed x u) (d : Steps p) {s t : Mode p} (e : Move u s t) :
    coeff (array x d) s.1 s.2 = coeff (array x d) t.1 t.2 := by
  obtain ⟨j,hj⟩ := e
  have scale (a : ZMod p) (r : ℕ) : x (a * u.val ^ r) = x a := by
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ,← mul_assoc,h,ih]
  unfold coeff
  conv_lhs => rw [← Equiv.sum_comp ((u^j).mulRight)]
  exact sum_congr rfl fun i _ => by
    change s.1 (i * (u^j).val) * (spin (x (0 + i * (u^j).val * d.toMul.val)) : ℂ) =
      t.1 i * (spin (x (0 + i * d.toMul.val)) : ℂ)
    rw [hj,show (u^j).val = u.val^j from rfl,zero_add,zero_add,mul_right_comm i,scale]

theorem relocate (h : Fixed x u) (d : Steps p) {M L : List (Mode p)}
    (e : List.Forall₂ (Move u) M L) :
    spectrum (array x d) M = spectrum (array x d) L := by
  induction e with
  | nil => rfl
  | cons e _ ih =>
    simp only [spectrum,List.map_cons,List.prod_cons] at *
    rw [move h d e,ih]

theorem closed_moment (t : Tie6 x y) (hx : Fixed x u) (hy : Fixed y u) (cl : Closes u)
    (M : List (Mode p)) (le : M.length = 6) (nz : ∀ s ∈ M, s.1 ≠ 0) :
    ∑ d, spectrum (array x d) M = ∑ d, spectrum (array y d) M := by
  obtain ⟨L,e,a⟩ := cl M le nz
  simp_rw [fun d => relocate hx d e,fun d => relocate hy d e]
  exact measured t L (by rw [← e.length_eq,le]) a

assert_kernel_only closed_moment

end Closing
end Spectral

end Law

end
end TetraStereo.Four
