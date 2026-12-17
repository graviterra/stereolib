import TetraStereo.Combinatorics.FourLawQDihedral

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Mirror
variable {N : ℕ} [Fact p.Prime] {x y : ZMod p → Unit → ℂ} {s : AddChar (ZMod p) ℂ}

open Select

def row (x : ZMod p → Bool) (d : Dir p) (L : List (ZMod p)) :=
  read L d x + read L (-d) x

theorem row_back (x : ZMod p → Bool) (d : Dir p) :
    back (signs (step 0 d x)) = signs (step 0 (-d) x) := by
  funext i a;simp [back,signs,step]

theorem combine {v w : ZMod p → Bool} {a b : Dir p}
    (eq : ∀ L : List (ZMod p), L.length ≤ 3 → row v a L = row w b L) :
    Together (signs (step 0 a v)) (signs (step 0 b w)) := by
  intro L hL
  rw [row_back,row_back,signs_sum,signs_sum,signs_sum,signs_sum,← Complex.ofReal_add,
    ← Complex.ofReal_add]
  exact congrArg Complex.ofReal (eq (L.map Prod.fst) (by rwa [List.length_map]))

theorem affine {n : ℕ} [NeZero n] {v w : ZMod n → Bool} {a b : Dir n}
    (e : ∃ i, signs (step 0 b w) = fun u => signs (step 0 a v) (i+u)) : w ∈ views v := by
  obtain ⟨i,h⟩ := e
  apply has_view.mpr
  refine ⟨i*a.val,b⁻¹*a,Or.inl ?_⟩
  funext j
  have g := congrFun (congrFun h (j*(b⁻¹).val)) ()
  apply signs_inj
  simpa [signs,step,add_mul,mul_assoc] using g

theorem one_row (hp : Odd p) {v w : ZMod p → Bool} {a b : Dir p}
    (eq : ∀ L : List (ZMod p), L.length ≤ 3 → row v a L = row w b L) : v ∈ views w := by
  have pool := combine (v := w) (w := v) (a := b) (b := a) (fun L h => (eq L h).symm)
  rcases dihedral hp (signs_rat _) (signs_rat _) pool with h|h
  · exact affine h
  rw [row_back] at h
  exact affine h

assert_kernel_only one_row

end Mirror
end Spectral

end Law

end
end TetraStereo.Four
