import TetraStereo.Combinatorics.FourLawUOdd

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

def combine (D : Data n) (k : ℕ) : List (ZMod n) → List (ZMod n) → ℚ
  | [], M => readSigns D k M
  | i::L, M => (combine D k L M + combine D k L (i::M))/2

def moment (D : Data n) (k : ℕ) (L : List (ZMod n)) := combine D k L []

variable [Fact p.Prime] {v : Word p}

theorem combination (hp : Odd p) (L M : List (ZMod p)) (le : L.length+M.length ≤ 6) :
    (combine (parityCounts 6 v) (ones v).card L M : ℝ) =
      total (fun z => mono L z * product M z) v := by
  induction L generalizing M with
  | nil =>
    rw [combine,signs_read hp M (by simpa using le)]
    simp [mono]
  | cons i L ih =>
    simp only [List.length_cons] at le
    rw [combine,Rat.cast_div,Rat.cast_ofNat,Rat.cast_add,
      ih M (by omega),ih (i::M) (by simp only [List.length_cons];omega)]
    unfold total
    rw [← sum_add_distrib,sum_div]
    refine sum_congr rfl fun m _ => ?_
    simp only [cons_prod]
    have e : spin (place v m i) = 2 * raw i (place v m) - 1 := by
      cases h : place v m i <;> norm_num [spin,raw,h]
    rw [e]
    simp only [mono,List.map_cons,List.prod_cons]
    ring

theorem moment_eq (hp : Odd p) (L : List (ZMod p)) (le : L.length ≤ 6) :
    (moment (parityCounts 6 v) (ones v).card L : ℝ) = total (mono L) v := by
  rw [moment,combination hp L [] le]
  simp [product]

theorem conditioned (hp : Odd p) (L : List (ZMod p)) (le : L.length ≤ 5) :
    (moment (parityCounts 6 v) (ones v).card (0::L) : ℝ) =
      (freq univ (place v) v : ℝ) * ∑ z ∈ blocks v, mono L z := by
  rw [moment_eq hp _ (by simp;omega),← rooted]
  rfl

assert_kernel_only conditioned

end Resolve
end Anchor
end Spectral

end Law

end
end TetraStereo.Four
