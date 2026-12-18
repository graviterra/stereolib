import TetraStereo.Combinatorics.FourLawUSpan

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

def eval (v : Index n → ℝ) (z : Word n) := ∑ j, v j * mono (letters j) z

omit [NeZero n] in
theorem mono_cost (L : List (ZMod n)) : Order raw L.length (mono L) := by
  induction L with
  | nil => exact Order.const _
  | cons i L ih =>
    rw [List.length_cons,Nat.add_comm]
    exact (Order.point i).mul ih

theorem eval_cost (v : Index n → ℝ) : Order raw 2 (eval v) :=
  Order.sum' _ (f := fun j z => v j * mono (letters j) z)
    fun j => (Order.const _).mul ((mono_cost _).raise (short j))

theorem coeffs (o : Order raw 2 f) : ∃ v, f = eval v := by
  apply generate o (fun g => ∃ v, g = eval v)
  · rintro _ _ ⟨v,rfl⟩ ⟨w,rfl⟩
    exact ⟨fun j => v j + w j,by funext z;simp [eval,add_mul,sum_add_distrib]⟩
  · rintro _ _ ⟨v,rfl⟩ ⟨w,rfl⟩
    exact ⟨fun j => v j - w j,by funext z;simp [eval,sub_mul,sum_sub_distrib]⟩
  intro c L h
  obtain ⟨j,rfl⟩ := all_pairs L h
  exact ⟨fun i => if i=j then c else 0,by funext z;simp [eval,ite_mul]⟩

def Models (x : Word n) (S : Finset (ZMod n)) (b : Word n) (A : Table (Index n)) (c : ℝ) :=
  ∀ i j, (A i j : ℝ) = c * ∑ z ∈ blocks x,
    mono (letters i) z * mono (letters j) z * (2 - ((diff S b z).card:ℝ))

variable {S : Finset (ZMod n)} {b : Word n} {A : Table (Index n)} {c : ℝ}

theorem models_symm (h : Models x S b A c) : symmetric A := by
  intro i j
  apply Rat.cast_injective (α := ℝ)
  rw [h,h]
  simp_rw [mul_comm (mono (letters i) _)]

assert_kernel_only coeffs

end Resolve
end Anchor
end Spectral

end Law

end
end TetraStereo.Four
