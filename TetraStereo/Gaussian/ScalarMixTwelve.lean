import TetraStereo.Gaussian.ScalarMixTripleRate
import TetraStereo.Gaussian.ScalarMixInvertible

/-!
# Graviterra — a collision of the entire integer profile on twelve copies

Five identities, five doublings and two shears give the same profile
at every integer length as six identities, four doublings and two
shears. Their optimal rates are different. The same common tests are
used on the same space in both cases.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle.Twelve

open Function Set Hat Shear ScalarTerms ScalarTable ScalarChain ScalarIteration

def a₁ : Finset (Copies 11) := {0,1,2,3,4}
def b₁ : Finset (Copies 11) := {5,6,7,8,9}
def a₂ : Finset (Copies 11) := {0,1,2,3,4,5}
def b₂ : Finset (Copies 11) := {6,7,8,9}

theorem apart₁ : Disjoint a₁ b₁ := by decide
theorem apart₂ : Disjoint a₂ b₂ := by decide

theorem a₁_value : fraction a₁ = 5 / 12 := by
  rw [fraction,show a₁.card = 5 by decide]; norm_num [Copies]
theorem b₁_value : fraction b₁ = 5 / 12 := by
  rw [fraction,show b₁.card = 5 by decide]; norm_num [Copies]
theorem a₂_value : fraction a₂ = 1 / 2 := by
  rw [fraction,show a₂.card = 6 by decide]; norm_num [Copies]
theorem b₂_value : fraction b₂ = 1 / 3 := by
  rw [fraction,show b₂.card = 4 by decide]; norm_num [Copies]

theorem rounding (n : ℕ) :
    max (((n:ℝ)+1)*(5/12)-1) 0 + max (((n:ℝ)+1)*(5/12)-1) 0 =
    max (((n:ℝ)+1)*(1/2)-1) 0 + max (((n:ℝ)+1)*(1/3)-1) 0 := by
  cases n with
  | zero => norm_num
  | succ n =>
    cases n with
    | zero => norm_num
    | succ n =>
      rw [Nat.cast_succ,Nat.cast_succ]
      have h := Nat.cast_nonneg (α := ℝ) n
      rw [max_eq_left (by linarith only [h] : 0 ≤ ((n:ℝ)+1+1+1)*(5/12)-1),
        max_eq_left (by linarith only [h] : 0 ≤ ((n:ℝ)+1+1+1)*(1/2)-1),
        max_eq_left (by linarith only [h] : 0 ≤ ((n:ℝ)+1+1+1)*(1/3)-1)]
      ring

variable (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)
  [Module ℚ (V (Copies 11) u hu)]

local notation "D" => shared 11 u hu
local notation "X₁" => tripleAction u hu a₁ b₁
local notation "X₂" => tripleAction u hu a₂ b₂

theorem identical : potential D X₁ = potential D X₂ := by
  funext n
  rw [formula 11 u hu a₁ b₁ apart₁,formula 11 u hu a₂ b₂ apart₂,
    a₁_value,b₁_value,a₂_value,b₂_value]
  exact rounding n

theorem rates : rate D X₁ = 5 / 12 ∧ rate D X₂ = 1 / 2 := by
  rw [triple_rate 11 u hu a₁ b₁ apart₁ (by rw [a₁_value,b₁_value]),
    triple_rate 11 u hu a₂ b₂ apart₂ (by rw [a₂_value,b₂_value]; norm_num),a₁_value,a₂_value]
  exact ⟨rfl,rfl⟩

theorem separate : Fractional D X₁ 1 (1/5) ∧ ¬ Fractional D X₂ 1 (1/5) := by
  have h : (1:ℝ)/5 ∈ Icc 0 1 := by norm_num [mem_Icc]
  let hD := raw 11 u hu
  rw [calibrate («D» := D) hD.inside hD.closed hD.linear (reference 11 u hu)
    (triple_graph u hu a₁ b₁) (triple_keep 11 u hu a₁ b₁) h,
    calibrate («D» := D) hD.inside hD.closed hD.linear (reference 11 u hu)
    (triple_graph u hu a₂ b₂) (triple_keep 11 u hu a₂ b₂) h,
    (rates u hu).1,(rates u hu).2]
  norm_num

#print axioms rounding
#print axioms identical
#print axioms rates
#print axioms separate

end Graviterra.Gaussian.Cycle.Twelve
end
