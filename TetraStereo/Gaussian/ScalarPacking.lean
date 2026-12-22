import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# Graviterra — attaining the rank bound by sharing scalar applications

An old encoding embeds the d input coordinates from a summand into h
ambient coordinates. The graph constraints on these h coordinates force
all d successive powers. We evaluate numerator and denominator at once,
then extend the partial graph by zero and compute its exact error range.
Existence with the required rank profile is a separate comparison theorem.
-/

noncomputable section
namespace Graviterra.ScalarPacking
open Function

variable {K E W F : Type*} [Field K]
  [AddCommGroup E] [Module K E] [AddCommGroup W] [Module K W]
  [AddCommGroup F] {d h : ℕ}

def value (p : Fin (d+1) → K) (u : K) := ∑ j, p j * u ^ (j : ℕ)

def read (p : Fin (d+1) → K) (z : Fin (d+1) → E) := ∑ j, p j • z j

def powers (u : K) (v : E) (j : Fin (d+1)) := u ^ (j : ℕ) • v

theorem read_powers (p : Fin (d+1) → K) (u : K) (v : E) :
    read p (powers u v) = value p u • v := by
  simp only [read, value, powers, Finset.sum_smul, mul_smul]

variable (enc : (Fin d → E) →ₗ[K] (Fin h → W)) (u : K)

/-- These are exactly h tests of an individual scalar graph. -/
def uses (z : Fin (d+1) → E) : Prop :=
  ∀ i, enc (fun j => z j.succ) i = u • enc (fun j => z j.castSucc) i

theorem decode (hinj : Injective enc) (z : Fin (d+1) → E) :
    uses enc u z ↔ z = powers u (z 0) := by
  constructor
  · intro hz
    have step : (fun j : Fin d => z j.succ) = u • (fun j : Fin d => z j.castSucc) := by
      apply hinj
      rw [map_smul]
      exact funext hz
    funext j
    induction j using Fin.induction with
    | zero => simp [powers]
    | succ i ih =>
      calc
        z i.succ = u • z i.castSucc := congrFun step i
        _ = powers u (z 0) i.succ := by
          rw [ih]
          simp only [powers, Fin.val_castSucc, Fin.val_succ, pow_succ', mul_smul]
  · intro hz
    have step : (fun j : Fin d => z j.succ) = u • (fun j : Fin d => z j.castSucc) := by
      funext j
      conv_lhs => rw [hz]
      change powers u (z 0) j.succ = u • z j.castSucc
      rw [congrFun hz j.castSucc]
      simp only [powers, Fin.val_castSucc, Fin.val_succ, pow_succ', mul_smul]
    intro i
    rw [step, map_smul]
    rfl

variable (p q : Fin (d+1) → K)

def partialGraph (x y : E) : Prop :=
  ∃ z : Fin (d+1) → E, uses enc u z ∧ x = read q z ∧ y = read p z

theorem packed (hinj : Injective enc) (hq : value q u ≠ 0) (x y : E) :
    partialGraph enc u p q x y ↔ y = (value p u / value q u) • x := by
  constructor
  · rintro ⟨z, hz, rfl, rfl⟩
    have hc := (decode enc u hinj z).mp hz
    rw [hc, read_powers, read_powers, ← mul_smul, div_mul_cancel₀ _ hq]
  · intro he
    let v := (value q u)⁻¹ • x
    refine ⟨powers u v, (decode enc u hinj _).mpr ?_, ?_, ?_⟩
    · simp [powers]
    · rw [read_powers]
      exact (smul_inv_smul₀ hq x).symm
    · rw [he, read_powers, div_eq_mul_inv, mul_smul]

def extendZero (a : K) (v : E × F) : E × F := (a • v.1, 0)

theorem packed_total (hinj : Injective enc) (hq : value q u ≠ 0) (x y : E × F) :
    (partialGraph enc u p q x.1 y.1 ∧ y.2 = 0) ↔
      y = extendZero (value p u / value q u) x := by
  rw [packed enc u p q hinj hq]
  exact ⟨fun h => Prod.ext h.1 h.2, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩

theorem error_range [Module K F] (a : K) (ha : a ≠ 0) :
    Set.range (fun v : E × F => a • v - extendZero a v) =
      {v : E × F | v.1 = 0} := by
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    change a • w.1 - a • w.1 = 0
    exact sub_self _
  · intro hv
    refine ⟨(0, a⁻¹ • v.2), Prod.ext ?_ ?_⟩
    · change a • (0 : E) - a • (0 : E) = v.1
      exact (sub_self _).trans (Eq.symm hv)
    · change a • a⁻¹ • v.2 - 0 = v.2
      rw [sub_zero, smul_inv_smul₀ ha]

#print axioms decode
#print axioms packed
#print axioms packed_total
#print axioms error_range

end Graviterra.ScalarPacking
end
