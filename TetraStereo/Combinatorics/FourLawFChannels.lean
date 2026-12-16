import TetraStereo.Combinatorics.FourLawFInner

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {k l : ℕ}

variable {n a : ℕ} [NeZero n]

def bit (z : ZMod 2) := decide (z = 1)

theorem bit_add : ∀ u v : ZMod 2, bit (u+v) = xor (bit v) (bit u) := by decide

def bits : ZMod 2 ≃ Bool where
  toFun := bit
  invFun := fun t => if t then 1 else 0
  left_inv := by intro z; revert z; decide
  right_inv := by intro t; cases t <;> decide

abbrev Channel (n a : ℕ) := {L : List (ZMod n) // L.length ≤ a}

def channels (a : ℕ) (x : ZMod n → Bool) (d : Frame n) (L : Channel n a) : ℂ :=
  feature x d.1.toMul (bit d.2) L.val

theorem channels_rat (a : ℕ) (x : ZMod n → Bool) : Rational (channels a x) := by
  intro d L
  exact trans_rat _ _

def request (t : Frame n × Channel n a) : Query n :=
  (t.1.1.toMul,bit t.1.2,t.2.val)

theorem channel_prod (x : ZMod n → Bool) (L : List (Frame n × Channel n a)) (d : Frame n) :
    shiftedProd (channels a x) L d =
      (sample (L.map request) x d.1.toMul (bit d.2) : ℂ) := by
  unfold shiftedProd sample
  rw [cast_prod,List.map_map,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro t _
  change (feature x (d.1.toMul * t.1.1.toMul).val (bit (d.2+t.1.2)) t.2.val : ℂ) =
    (feature x (t.1.1.toMul.val*d.1.toMul.val) (xor (bit t.1.2) (bit d.2)) t.2.val : ℂ)
  rw [bit_add,Units.val_mul,mul_comm]

theorem channel_sum (x : ZMod n → Bool) (L : List (Frame n × Channel n a)) :
    ∑ d, shiftedProd (channels a x) L d = (outer (L.map request) x : ℂ) := by
  rw [Fintype.sum_prod_type,outer,Complex.ofReal_sum]
  refine sum_bij (fun d _ => d.toMul.val)
    (fun d _ => (mem_generators _).mpr ⟨d.toMul,rfl⟩) ?_ ?_ ?_
  · intro d _ e _ h
    exact congrArg Additive.ofMul (Units.ext h : d.toMul = e.toMul)
  · intro d hd
    obtain ⟨u,rfl⟩ := (mem_generators d).mp hd
    exact ⟨Additive.ofMul u,mem_univ _,rfl⟩
  intro d _
  simp only [channel_prod,Complex.ofReal_add]
  rw [show (∑ b : ZMod 2, (sample (L.map request) x d.toMul (bit b) : ℂ)) =
    ∑ b : Bool, (sample (L.map request) x d.toMul b : ℂ) from
      Equiv.sum_comp bits (fun b => (sample (L.map request) x d.toMul b : ℂ))]
  simp [add_comm]

assert_kernel_only channel_sum

end Spectral

end Law

end
end TetraStereo.Four
