import TetraStereo.Combinatorics.FourLawUSearch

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

theorem twice {b z : Word n} (e : wt b = wt z) :
    ((diff univ b z).card : ℝ) = 2 * missing b z := by
  have h (i) : (if b i ≠ z i then (1:ℝ) else 0) =
      2*(raw i b - raw i b * raw i z) + raw i z - raw i b := by
    cases a : b i <;> cases c : z i <;> norm_num [raw,a,c]
  unfold diff
  rw [← sum_boole]
  simp_rw [h]
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← wt,← wt,e,expand_missing]
  ring

theorem final_pass {b : Word n} (e : wt b = wt x) :
    pass x univ b ↔ ∃ f : Scalar n, Order raw 2 f ∧ 0 < ∑ z ∈ blocks x, margin b f z := by
  have h (f : Scalar n) : ∑ z ∈ blocks x, reward univ b f z = 2 * ∑ z ∈ blocks x, margin b f z := by
    rw [mul_sum]
    refine sum_congr rfl fun z hz => ?_
    rw [reward,twice (e.trans (block_wt hz).symm),margin]
    ring
  unfold pass
  simp_rw [h]
  simp

theorem forced {b : Word n} (p : pass x univ b) (e : wt b = wt x) : b ∈ blocks x := by
  obtain ⟨f,_,a⟩ := (final_pass e).mp p
  by_contra bad
  apply a.not_ge
  exact sum_nonpos (fun z hz => mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
    (sub_nonpos.mpr (apart (e.trans (block_wt hz).symm) (by rintro rfl; exact bad hz))))

def answer (test : Oracle n) (k : ℕ) (L : List (ZMod n)) :=
  (front test L).filter fun b => (ones b).card = k

variable {test : Oracle n} {L : List (ZMod n)}

theorem sound (h : Correct x test) (full : L.toFinset = univ) :
    answer test (ones x).card L ⊆ blocks x := by
  intro b hb
  obtain ⟨m,e⟩ := mem_filter.mp hb
  have g := (valid h m).2
  rw [full] at g
  exact forced g (by rw [wt_card,wt_card,e])

theorem succeeds (h : Correct x test) (full : L.toFinset = univ) :
    (answer test (ones x).card L).Nonempty ↔ Wins x := by
  constructor
  · rintro ⟨b,hb⟩
    have m := sound h full hb
    have g := (valid h (mem_filter.mp hb).1).2
    rw [full] at g
    exact ⟨b,m,(final_pass (block_wt m)).mp g⟩
  rintro ⟨b,hb,w⟩
  have g := survive (L := L) (b := b) h (by rw [full]; exact (final_pass (block_wt hb)).mpr w)
  rw [full,show clip univ b = b by funext i; simp [clip]] at g
  have e := block_wt hb
  rw [wt_card,wt_card] at e
  exact ⟨b,mem_filter.mpr ⟨g,by exact_mod_cast e⟩⟩

assert_kernel_only succeeds
assert_kernel_only sound

end Resolve
end Anchor
end Spectral

end Law

end
end TetraStereo.Four
