import TetraStereo.Gaussian.ProbeStages
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Graviterra — finite packing bound for one observation

At required distance δ, a family of integer powers of the tensor
shear distinguished by any one probe injects into the residue classes
modulo 2^floor(N(1-δ)). The bound holds at every positive depth.
-/

noncomputable section
namespace Graviterra.Probe.FiniteStage
open Shear Function

variable {I J : Type} [Finite I] [Nonempty I] {N m : ℕ}
  (P : AddSubgroup (I → Stage N m)) (a : J → ℤ) (hN : 0 < N)
  {δ : ℝ} (h : 0 < δ) (h' : δ ≤ 1)
  (sep : ∀ i j, i ≠ j →
    δ ≤ gap (P.map (translate I N m (a i))) (P.map (translate I N m (a j))))

include P hN h h' sep

theorem residues :
    Injective (fun i => (a i : ZMod (2^⌊(N:ℝ)*(1-δ)⌋₊))) := by
  let u := ⌊(N:ℝ)*(1-δ)⌋₊
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hu : u + 1 ≤ N := by
    apply Nat.succ_le_of_lt
    have he : (u:ℝ) ≤ N*(1-δ) := Nat.floor_le (mul_nonneg hn.le (sub_nonneg.mpr h'))
    apply Nat.cast_lt (α := ℝ) |>.mp
    linarith only [he,mul_pos hn h]
  intro i j eq
  by_contra ne
  have e := (ZMod.intCast_eq_intCast_iff_dvd_sub (a j) (a i) (2^u)).mp eq.symm
  rw [Nat.cast_pow,Nat.cast_ofNat] at e
  have hd : (2:ℤ)^(u+1) ∣ 2*(a i-a j) := by
    rw [pow_succ']
    exact mul_dvd_mul_left _ e
  have he := (sep i j ne).trans (arbitrary_probe P (a i) (a j) hN hu hd)
  have hfloor : (N:ℝ)*(1-δ) < (u:ℝ)+1 := Nat.lt_floor_add_one _
  have he' : ((u+1:ℕ):ℝ)/N ≤ 1 - δ := by linarith only [he]
  rw [div_le_iff₀ hn,Nat.cast_succ] at he'
  linarith only [he',hfloor]

theorem packing :
    Nat.card J ≤ 2^⌊(N:ℝ)*(1-δ)⌋₊ := by
  have b := Nat.card_le_card_of_injective _ (residues P a hN h h' sep)
  rwa [Nat.card_zmod] at b

#print axioms residues
#print axioms packing

end Graviterra.Probe.FiniteStage
