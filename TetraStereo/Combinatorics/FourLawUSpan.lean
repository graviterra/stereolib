import TetraStereo.Combinatorics.FourLawUSweep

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

def mono (L : List (ZMod n)) (x : Word n) := (L.map (fun i => raw i x)).prod

omit [NeZero n] in
theorem generate (o : Order raw k f) (P : Scalar n → Prop)
    (a : ∀ u v, P u → P v → P (fun z => u z + v z))
    (b : ∀ u v, P u → P v → P (fun z => u z - v z))
    (m : ∀ c : ℝ, ∀ L : List (ZMod n), L.length ≤ k → P (fun z => c * mono L z)) :
    P f := by
  induction o generalizing P with
  | const c => simpa [mono] using m c [] (by simp)
  | point i => simpa [mono] using m 1 [i] (by simp)
  | add _ _ u v => exact a _ _ (u P a b m) (v P a b m)
  | sub _ _ u v => exact b _ _ (u P a b m) (v P a b m)
  | raise _ le ih => exact ih P a b (fun c L h => m c L (h.trans le))
  | @mul l j u v _ _ ih jh =>
    apply ih (fun w => P (fun z => w z * v z))
    · intro f g i q; simp only [add_mul]; exact a _ _ i q
    · intro f g i q; simp only [sub_mul]; exact b _ _ i q
    intro c L h
    apply jh (fun w => P (fun z => c * mono L z * w z))
    · intro f g i q; simp only [mul_add]; exact a _ _ i q
    · intro f g i q; simp only [mul_sub]; exact b _ _ i q
    intro d M g
    have e : (fun z => c * mono L z * (d * mono M z)) = fun z => c*d * mono (L++M) z := by
      funext z;simp only [mono,List.map_append,List.prod_append];ring
    rw [e]
    exact m _ _ (by rw [List.length_append];omega)

abbrev Index (n : ℕ) := Option (ZMod n) × Option (ZMod n)
def letters (j : Index n) := j.1.toList ++ j.2.toList

omit [NeZero n] in
theorem short (j : Index n) : (letters j).length ≤ 2 := by
  rcases j with ⟨_|a,_|b⟩ <;> simp [letters]

omit [NeZero n] in
theorem all_pairs (L : List (ZMod n)) (h : L.length ≤ 2) :
    ∃ j : Index n, letters j = L := by
  match L with
  | [] => exact ⟨(none,none),rfl⟩
  | [a] => exact ⟨(some a,none),rfl⟩
  | [a,b] => exact ⟨(some a,some b),rfl⟩
  | _::_::_::_ => simp at h;omega

assert_kernel_only generate

end Resolve
end Anchor
end Spectral

end Law

end
end TetraStereo.Four
