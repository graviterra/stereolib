import TetraStereo.Combinatorics.FourLawQResults

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Fold
open Select
open scoped Classical
variable [Fact p.Prime] {x y : ZMod p → Bool} {k : ℕ}

abbrev Paint := Bool × Bool × Bool

def draw (p : ℕ) (c : ZMod p) (b : Paint) (z : ZMod p) :=
  if z-c = 0 then b.1 else if (z-c)^((p-1)/2) = 1 then b.2.1 else b.2.2

def sample (x : ZMod p → Bool) (c : ZMod p) : Paint := (x c,x (c+1),x (c+(-1)))

def AtCenter (x : ZMod p → Bool) (c : ZMod p) :=
  ∀ i, x (c+i*4) = x (c+i)

theorem fourth (large : 7 ≤ p) : (4:ZMod p)^((p-1)/2) = 1 := by
  have two : (2:ZMod p) ≠ 0 := by simpa using small_unit 2 (by decide) (by omega : 2<p)
  have hp := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  obtain ⟨m,e⟩ := hp
  rw [show (4:ZMod p) = 2^2 by ring,← pow_mul,show 2*((p-1)/2) = p-1 by omega]
  exact ZMod.pow_card_sub_one_eq_one two

theorem neg_class (hq : ((p-1)/2).Prime) (large : 7 ≤ p) :
    (-1:ZMod p)^((p-1)/2) = -1 ∧ (-1:ZMod p) ≠ 1 := by
  have odd := hq.odd_of_ne_two (by omega)
  refine ⟨odd.neg_one_pow,fun e => ?_⟩
  apply small_unit 2 (by decide) (by omega : 2<p)
  rw [show ((2:ℕ):ZMod p) = 1+1 by norm_num]
  nth_rw 1 [← e]
  exact neg_add_cancel _

theorem draw_centered (large : 7 ≤ p) (c : ZMod p) (b : Paint) :
    AtCenter (draw p c b) c := by
  have four : (4:ZMod p) ≠ 0 := by simpa using small_unit 4 (by decide) (by omega : 4<p)
  intro i
  simp [draw,mul_pow,four,fourth large]

theorem sample_draw (hq : ((p-1)/2).Prime) (large : 7 ≤ p) (c : ZMod p) (b : Paint) :
    sample (draw p c b) c = b := by
  obtain ⟨a,d⟩ := neg_class hq large
  simp [sample,draw,a,d]

assert_kernel_only sample_draw

end Fold
end Spectral

end Law

end
end TetraStereo.Four
