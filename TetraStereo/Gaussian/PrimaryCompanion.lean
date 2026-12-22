import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Real.Basic

/-!
# Graviterra — one comparison realizes a polynomial kernel

For a monic polynomial of positive degree, agreement with the transposed
companion on any number of repeated vector coordinates is precisely the list
of iterates of a root vector. No finite-dimensionality of V is used.
-/

noncomputable section
namespace Graviterra.Primary.Companion

open Polynomial LinearMap
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {n : ℕ} {p : K[X]} (T : Module.End K V)

def diagonal (n : ℕ) : Module.End K (Fin (n+1) → V) :=
  LinearMap.pi fun i => T.comp (LinearMap.proj i)

def shift (p : K[X]) (n : ℕ) : Module.End K (Fin (n+1) → V) :=
  LinearMap.pi fun i =>
    if h : i.val + 1 < n + 1 then LinearMap.proj ⟨i.val+1,h⟩
    else -(∑ j : Fin (n+1), p.coeff j.val • (LinearMap.proj j :
      (Fin (n+1) → V) →ₗ[K] V))

def orbit (n : ℕ) : V →ₗ[K] (Fin (n+1) → V) :=
  LinearMap.pi fun i => T ^ i.val

theorem orbit_zero (v : V) : orbit T n v 0 = v := by
  simp [orbit]

theorem orbit_injective (n : ℕ) : Function.Injective (orbit T n) := by
  intro v w h
  simpa only [orbit_zero] using congrFun h 0

theorem shift_early (p : K[X]) (v : Fin (n+1) → V) (i : Fin (n+1))
    (h : i.val < n) :
    shift p n v i = v ⟨i.val+1, Nat.succ_lt_succ h⟩ := by
  simp only [shift, LinearMap.pi_apply, dif_pos (Nat.succ_lt_succ h), proj_apply]

theorem shift_last (p : K[X]) (v : Fin (n+1) → V) :
    shift p n v (Fin.last n) = -(∑ i : Fin (n+1), p.coeff i.val • v i) := by
  simp [shift, LinearMap.sum_apply]

theorem orbit_early (v : V) (i : Fin (n+1)) (h : i.val < n) :
    diagonal T n (orbit T n v) i = orbit T n v ⟨i.val+1, Nat.succ_lt_succ h⟩ := by
  simp only [diagonal, orbit, LinearMap.pi_apply, comp_apply, proj_apply]
  rw [pow_succ', Module.End.mul_apply]

theorem eval_monic (hp : p.Monic) (hd : p.natDegree = n+1) (v : V) :
    aeval T p v = (∑ i : Fin (n+1), p.coeff i.val • (T ^ i.val) v) +
      (T ^ (n+1)) v := by
  have hc : p.coeff (n+1) = 1 := hd ▸ (show p.coeff p.natDegree = 1 from hp)
  rw [aeval_eq_sum_range, hd, Finset.sum_range_succ, hc, one_smul]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [Fin.sum_univ_eq_sum_range (fun i => p.coeff i • (T ^ i) v)]

theorem orbit_last (hp : p.Monic) (hd : p.natDegree = n+1) (v : V) :
    diagonal T n (orbit T n v) (Fin.last n) =
      shift p n (orbit T n v) (Fin.last n) ↔ aeval T p v = 0 := by
  rw [shift_last, eval_monic T hp hd v]
  simp only [diagonal, orbit, LinearMap.pi_apply, comp_apply, proj_apply, Fin.val_last]
  rw [pow_succ', Module.End.mul_apply, ← add_eq_zero_iff_eq_neg', add_comm]

theorem agreement_orbit (hp : p.Monic) (hd : p.natDegree = n+1) (v : V) :
    orbit T n v ∈ ker (diagonal T n - shift p n) ↔ v ∈ ker (aeval T p) := by
  rw [mem_ker, LinearMap.sub_apply, sub_eq_zero, mem_ker]
  constructor
  · intro h
    exact (orbit_last T hp hd v).mp (congrFun h (Fin.last n))
  intro h
  funext i
  by_cases hi : i.val < n
  · rw [shift_early _ _ _ hi, orbit_early _ _ _ hi]
  · have he : i = Fin.last n := Fin.ext (by rw [Fin.val_last]; omega)
    rw [he]
    exact (orbit_last T hp hd v).mpr h

theorem agreement_forces_iterates {y : Fin (n+1) → V}
    (hy : y ∈ ker (diagonal T n - shift p n)) :
    orbit T n (y 0) = y := by
  rw [mem_ker, LinearMap.sub_apply, sub_eq_zero] at hy
  funext i
  induction i using Fin.induction with
  | zero => exact orbit_zero _ _
  | succ i ih =>
    have h := congrFun hy i.castSucc
    rw [shift_early _ _ _ i.isLt] at h
    have ho := orbit_early T (y 0) i.castSucc i.isLt
    change T (orbit T n (y 0) i.castSucc) = orbit T n (y 0) i.succ at ho
    rw [ih] at ho
    exact ho.symm.trans h

theorem agreement_eq (hp : p.Monic) (hd : p.natDegree = n+1) :
    ker (diagonal T n - shift p n) = (ker (aeval T p)).map (orbit T n) := by
  refine le_antisymm ?_ ?_
  · intro y hy
    have he := agreement_forces_iterates T hy
    exact ⟨y 0, (agreement_orbit T hp hd _).mp (he.symm ▸ hy), he⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact (agreement_orbit T hp hd v).mpr hv

/-- A single projection recovers the whole kernel, including all witnesses. -/
theorem readout (hp : p.Monic) (hd : p.natDegree = n+1) :
    (ker (diagonal T n - shift p n)).map (LinearMap.proj 0) = ker (aeval T p) := by
  rw [agreement_eq T hp hd, ← Submodule.map_comp]
  have h : (LinearMap.proj 0).comp (orbit T n) = LinearMap.id := by
    ext v
    exact orbit_zero (n := n) T v
  rw [h, Submodule.map_id]

/-- The agreement rank on the repeated carrier. The only assumptions
are nonincrease of image rank along the two indicated maps. -/
theorem rank_eq (hp : p.Monic) (hd : p.natDegree = n+1)
    (r : Submodule K V → ℝ) (s : Submodule K (Fin (n+1) → V) → ℝ)
    (list_bound : s ((ker (aeval T p)).map (orbit T n)) ≤ r (ker (aeval T p)))
    (coord_bound : r ((ker (diagonal T n - shift p n)).map (LinearMap.proj 0))
      ≤ s (ker (diagonal T n - shift p n))) :
    s (ker (diagonal T n - shift p n)) = r (ker (aeval T p)) := by
  rw [readout T hp hd] at coord_bound
  rw [← agreement_eq T hp hd] at list_bound
  exact le_antisymm list_bound coord_bound

end Graviterra.Primary.Companion

#print axioms Graviterra.Primary.Companion.orbit_injective
#print axioms Graviterra.Primary.Companion.agreement_eq
#print axioms Graviterra.Primary.Companion.readout
#print axioms Graviterra.Primary.Companion.rank_eq
