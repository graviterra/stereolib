import TetraStereo.Combinatorics.FourLawQSharp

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

def twice (p : ℕ) : Steps p →+ Steps p where
  toFun d := d+d
  map_zero' := zero_add _
  map_add' := by intros;abel

abbrev Half (p : ℕ) := ↥(twice p).range
def proj (p : ℕ) := (twice p).rangeRestrict

theorem onto (p : ℕ) : Function.Surjective (proj p) := (twice p).rangeRestrict_surjective

theorem fibers (v w : Steps p) :
    proj p v = proj p w ↔ v.toMul = w.toMul ∨ v.toMul = -w.toMul := by
  constructor
  · intro h
    have e : v.toMul.val ^ 2 = w.toMul.val ^ 2 := by
      rw [sq,sq]
      exact congrArg (fun a : Half p => a.val.toMul.val) h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with e|e
    · exact .inl (Units.ext e)
    exact .inr (Units.ext e)
  intro h
  apply Subtype.ext
  apply Additive.toMul.injective
  change v.toMul * v.toMul = w.toMul * w.toMul
  rcases h with h|h <;> rw [h]
  exact neg_mul_neg _ _

theorem size (hp : Odd p) : Fintype.card (Half p) = (p-1)/2 := by
  have hn : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    obtain ⟨m,hm⟩ := hp;omega
  have z (i : Steps p) : (if proj p i = 0 then (1:ℂ) else 0) =
      (if i = 0 then 1 else 0) + (if i = Select.rev p then 1 else 0) := by
    have e : proj p i = 0 ↔ i = 0 ∨ i = Select.rev p := by
      rw [← map_zero (proj p),fibers]
      rfl
    have h : Select.rev p ≠ 0 := opposite hn 1
    simp only [e]
    split_ifs <;> first | rfl | grind
  have b := balance (proj p) (onto p) (fun t => if t = 0 then (1:ℂ) else 0)
  simp only [z,sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte,mul_one] at b
  have u : Fintype.card (Half p) * (1+1) = Fintype.card (Steps p) := by exact_mod_cast b
  unfold Steps at u
  rw [Fintype.card_additive,ZMod.card_units_eq_totient,Nat.totient_prime (Fact.out : p.Prime)] at u
  omega

theorem half_cyclic : IsAddCyclic (Half p) := inferInstance

assert_kernel_only size

end Fold
end Spectral

end Law

end
end TetraStereo.Four
