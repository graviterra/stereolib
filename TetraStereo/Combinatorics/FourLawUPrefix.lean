import TetraStereo.Combinatorics.FourLawUScore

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

abbrev Word (n : ℕ) := ZMod n → Bool
variable {S T : Finset (ZMod n)} {b : Word n}

def clip (S : Finset (ZMod n)) (b : Word n) : Word n :=
  fun i => if i ∈ S then b i else false

def diff (S : Finset (ZMod n)) (b z : Word n) :=
  S.filter fun i => b i ≠ z i

def reward (S : Finset (ZMod n)) (b : Word n) (f : Scalar n) (z : Word n) :=
  f z ^ 2 * (2 - ((diff S b z).card : ℝ))

def pass (x : Word n) (S : Finset (ZMod n)) (b : Word n) :=
  ∃ f : Scalar n, Order raw 2 f ∧ 0 < ∑ z ∈ blocks x, reward S b f z

omit [NeZero n] in
theorem clip_clip (h : S ⊆ T) (b : Word n) : clip S (clip T b) = clip S b := by
  funext i
  by_cases e : i ∈ S
  · simp [clip,e,h e]
  simp [clip,e]

omit [NeZero n] in
theorem mismatch (s : ZMod n) (b : Word n) :
    Order raw 1 (fun z => if b s ≠ z s then (1 : ℝ) else 0) := by
  cases e : b s
  · convert Order.point (site := raw (S := ZMod n)) s using 1
    funext z; cases c : z s <;> simp [raw,c]
  · convert ((Order.const (1 : ℝ)).raise (by decide : 0 ≤ 1)).sub
      (Order.point (site := raw (S := ZMod n)) s) using 1
    funext z; cases c : z s <;> simp [raw,c]

omit [NeZero n] in
theorem reward_cost (S : Finset (ZMod n)) (b : Word n) (o : Order raw 2 f) :
    Order raw 5 (reward S b f) := by
  have d : Order raw 1 (fun z => ((diff S b z).card : ℝ)) := by
    have e := Order.sum' S (f := fun i (z : Word n) => if b i ≠ z i then (1:ℝ) else 0)
      fun i => mismatch i b
    simpa only [diff,← sum_filter,sum_const,nsmul_eq_mul,mul_one] using e
  simp only [show reward S b f = fun z => f z ^ 2 * (2 - ((diff S b z).card : ℝ)) from rfl,sq]
  exact (o.mul o).mul (((Order.const _).raise (by decide)).sub d)

theorem earlier (h : S ⊆ T) (p : pass x T b) : pass x S (clip S b) := by
  obtain ⟨f,o,a⟩ := p
  refine ⟨f,o,lt_of_lt_of_le a (sum_le_sum fun z _ => ?_)⟩
  have sub : diff S (clip S b) z ⊆ diff T b z := by
    intro i hi
    obtain ⟨e,ne⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨h e,by simpa [clip,e] using ne⟩
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (by exact_mod_cast card_le_card sub) _) (sq_nonneg _)

theorem close (p : pass x S b) : ∃ z ∈ blocks x, (diff S b z).card ≤ 1 := by
  obtain ⟨f,_,a⟩ := p
  by_contra! bad
  apply a.not_ge
  refine sum_nonpos fun z hz => mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr ?_)
  exact_mod_cast (show 2 ≤ (diff S b z).card from bad z hz)

assert_kernel_only close

end Resolve
end Anchor
end Spectral

end Law

end
end TetraStereo.Four
