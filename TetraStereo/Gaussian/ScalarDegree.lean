import TetraStereo.Gaussian.ScalarCauchy
import TetraStereo.Gaussian.ScalarOrbit
import Mathlib.Tactic.Linarith

/-!
# Graviterra — rank lower bounds for computing rational functions

This proves the lower bound from DEGREE.md after passage to one old relation
and the auxiliary scalar field. The d preimages are indexed by I. The inputs
include the rank identities of the distinguished tests, their agreement
ranks k and b at the two families of scalars and the size h of the wire.
-/

noncomputable section
namespace Graviterra.ScalarDegree

open Graviterra.ScalarCauchy Graviterra.ScalarOrbit Function

variable {K V E I : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup E] [Module K E] [Fintype I]
variable (L : Submodule K ((V × V) × (E × E))) (u : K) (s t : I → K)

/-- The two projections of the pooled relation and product dimensions.
The rank laws are needed only on the indicated spaces. -/
structure Ranks where
  unary : Set V → ℝ
  block : Set (I → V) → ℝ
  wires : Set E → ℝ
  total : Set ((I → V) × E) → ℝ
  zero : unary {0} = 0
  product : ∀ z : I → K, block (allowed L u z) = ∑ i, unary (agreement L u (z i))
  project : block (Prod.fst '' (pool L u t : Set ((I → V) × E))) ≤
    total (pool L u t)
  nullity : total (pool L u t) =
    block (cancel L u t) + wires (Prod.snd '' (pool L u t : Set ((I → V) × E)))
  inject : Injective (transform (V := V) s t) →
    block (transform s t '' cancel L u t) = block (cancel L u t)
  mono : transform s t '' cancel L u t ⊆ allowed L u s →
    block (transform s t '' cancel L u t) ≤ block (allowed L u s)

variable (R : Ranks L u s t) {h k b a : ℝ}

def Budget (h : ℝ) : Prop :=
  R.wires (Prod.snd '' (pool L u t : Set ((I → V) × E))) ≤ h

theorem wire_bound (hs : Injective s) (ht : Injective t) (apart : ∀ i j, s i ≠ t j)
    (lim : Budget L u s t R h)
    (near : ∀ i, R.unary (agreement L u (t i)) = k)
    (far : ∀ i, R.unary (agreement L u (s i)) = b) :
    (Fintype.card I : ℝ) * (k-b) ≤ h := by
  have lower := R.project
  rw [projected, R.product, R.nullity] at lower
  have upper := R.mono (cancel_transform L u s t apart)
  rw [R.inject (injective s t hs ht apart), R.product] at upper
  simp only [near, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at lower
  simp only [far, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at upper
  unfold Budget at lim
  rw [mul_sub]
  linarith only [lower,upper,lim]

/-- For a relation of rank a, the two intersections with distinct slopes
are disjoint. Their rank sum is the input inequality b + k ≤ a. -/
theorem relation_bound [Nonempty I]
    (hs : Injective s) (ht : Injective t) (apart : ∀ i j, s i ≠ t j)
    (lim : Budget L u s t R h)
    (near : ∀ i, R.unary (agreement L u (t i)) = k)
    (far : ∀ i, R.unary (agreement L u (s i)) = b)
    (disjoint : b + k ≤ a) :
    1 - h / (Fintype.card I : ℝ) ≤ 1 + a - 2*k := by
  have hd : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hw := wire_bound L u s t R hs ht apart lim near far
  rw [mul_comm] at hw
  linarith only [disjoint,(le_div_iff₀ hd).mpr hw]

/-- An independent second slope cannot agree with a total operator
if its infinitely many translates have the same agreement rank. -/
theorem generic_zero (r : K) (A : Module.End K V) (c : ℕ → K)
    (f : Injective c) (hc : c 0 = u)
    (B : Rank K V) (good : ∀ i, B.good (agree A (fun j => c j • LinearMap.id) i))
    (same : ∀ i, B.dim (agree A (fun j => c j • LinearMap.id) i) =
      B.dim (agree A (fun j => c j • LinearMap.id) 0))
    (present : ∀ v, v ∈ agreement L u r ↔ A v = u • v) :
    agreement L u r = {0} := by
  let C := fun j => c j • (LinearMap.id : Module.End K V)
  have sep : Separated A C := by
    constructor
    · intro i v
      exact A.map_smul (c i) v
    · intro i j v
      exact smul_comm (c i) (c j) v
    · intro i j hij v hv
      have hz : (c i - c j) • v = 0 := by
        rw [sub_smul, sub_eq_zero]
        exact hv
      exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (f.ne hij.ne))
  have hz := no_agreement A C B sep good same
  ext v
  have hv := mem_agree A C (i := 0) (x := v)
  rw [hz,Submodule.mem_bot] at hv
  rw [present,Set.mem_singleton_iff,hv]
  simp only [C, LinearMap.smul_apply, LinearMap.id_apply, hc]

theorem total_bound [Nonempty I]
    (hs : Injective s) (ht : Injective t) (apart : ∀ i j, s i ≠ t j)
    (lim : Budget L u s t R h)
    (near : ∀ i, R.unary (agreement L u (t i)) = k)
    (far : ∀ i, agreement L u (s i) = {0}) :
    1 - h / (Fintype.card I : ℝ) ≤ 1 - k := by
  have hd : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hw := wire_bound L u s t R hs ht apart lim near (b := 0)
    (fun i => by rw [far,R.zero])
  rw [sub_zero,mul_comm] at hw
  exact sub_le_sub_left ((le_div_iff₀ hd).mpr hw) _

#print axioms wire_bound
#print axioms relation_bound
#print axioms generic_zero
#print axioms total_bound

end Graviterra.ScalarDegree
