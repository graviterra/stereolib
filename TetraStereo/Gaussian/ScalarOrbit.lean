import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Data.Real.Archimedean
import Mathlib.LinearAlgebra.Prod

/-!
# Graviterra — separation by an infinite orbit of operators

A graph-defined observer commutes with every invisible scalar. If a transport
fixes the observer and produces an infinite orbit of commuting scalars with
injective differences, then the observer agrees with none of them on any
nonzero vector. The rank assumptions below apply only to designated
subspaces, so they do not require finite Hamel dimension.

This file proves the abstract separation step. Constructing the Gaussian
representation and its shear field remains a separate input.
-/

noncomputable section
namespace Graviterra.ScalarOrbit

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Only the needed unary consequences of the ranked lattice axioms. -/
structure Rank (K V : Type*) [Field K] [AddCommGroup V] [Module K V] where
  good : Submodule K V → Prop
  dim : Submodule K V → ℝ
  bot : good ⊥
  zero : dim ⊥ = 0
  one : dim ⊤ = 1
  sup : ∀ {S T}, good S → good T → good (S ⊔ T)
  lt : ∀ {S T}, good S → good T → S < T → dim S < dim T
  top : good ⊤
  add : ∀ {S T}, good S → good T → Disjoint S T → dim (S ⊔ T) = dim S + dim T

variable (B : Module.End K V) (C : ℕ → Module.End K V)

/-- The vectors on which the observer agrees with the scalar at index i. -/
def agree (i : ℕ) : Submodule K V := LinearMap.ker (B - C i)

theorem mem_agree {i : ℕ} {x : V} : x ∈ agree B C i ↔ B x = C i x := by
  rw [agree, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]

/-- The sum of the first n coincidence spaces. -/
def initial : ℕ → Submodule K V
  | 0 => ⊥
  | n + 1 => initial n ⊔ agree B C n

/-- Pairwise commutation with separation on every nonzero vector. -/
structure Separated : Prop where
  bc : ∀ i x, B (C i x) = C i (B x)
  cc : ∀ i j x, C i (C j x) = C j (C i x)
  apart : ∀ i j, i < j → ∀ x, C i x = C j x → x = 0

theorem agree_stable (h : Separated B C) (i j : ℕ) {x : V} (hx : x ∈ agree B C i) :
    (B - C j) x ∈ agree B C i := by
  rw [mem_agree] at hx
  rw [mem_agree, LinearMap.sub_apply, map_sub, map_sub]
  exact congrArg₂ (· - ·) ((congrArg B hx).trans (h.bc i x))
    ((h.bc j x).trans ((congrArg (C j) hx).trans (h.cc j i x)))

theorem initial_stable (h : Separated B C) (j n : ℕ) {x : V} (hx : x ∈ initial B C n) :
    (B - C j) x ∈ initial B C n := by
  induction n generalizing x with
  | zero =>
    simp only [initial, Submodule.mem_bot] at hx ⊢
    rw [hx, map_zero]
  | succ n ih =>
    rw [initial, Submodule.mem_sup] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := hx
    rw [initial, map_add]
    exact Submodule.add_mem_sup (ih hu) (agree_stable B C h n j hv)

/-- Pairwise trivial intersections alone would be insufficient. The next
coincidence space misses the *sum* of the earlier ones. -/
theorem initial_disjoint (h : Separated B C) (n j : ℕ) (hnj : n ≤ j) :
    Disjoint (initial B C n) (agree B C j) := by
  induction n generalizing j with
  | zero =>
    rw [initial]
    exact disjoint_bot_left
  | succ n ih =>
    refine Submodule.disjoint_def.mpr ?_
    intro x hx hj
    have hh : (B - C n) x ∈ initial B C n := by
      rw [initial, Submodule.mem_sup] at hx
      obtain ⟨u, hu, v, hv, rfl⟩ := hx
      have hv' : (B - C n) v = 0 := (LinearMap.mem_ker.mp hv)
      rw [map_add, hv', add_zero]
      exact initial_stable B C h n n hu
    have hz := Submodule.disjoint_def.mp (ih j (Nat.le_of_succ_le hnj))
      ((B - C n) x) hh (agree_stable B C h j n hj)
    rw [LinearMap.sub_apply, sub_eq_zero] at hz
    exact h.apart n j hnj x (hz.symm.trans ((mem_agree B C).mp hj))

variable (R : Rank K V)

/-- The finite packing estimate, with no convergence assumption. -/
theorem packing (h : Separated B C) (good : ∀ i, R.good (agree B C i))
    (same : ∀ i, R.dim (agree B C i) = R.dim (agree B C 0)) (n : ℕ) :
    (n : ℝ) * R.dim (agree B C 0) ≤ 1 := by
  have step : R.good (initial B C n) ∧
      R.dim (initial B C n) = (n : ℝ) * R.dim (agree B C 0) := by
    induction n with
    | zero => simpa only [initial, Nat.cast_zero, zero_mul, R.zero, and_true] using R.bot
    | succ n ih =>
      rw [initial]
      refine ⟨R.sup ih.1 (good n), ?_⟩
      rw [R.add ih.1 (good n) (initial_disjoint B C h n n le_rfl), ih.2, same n,
        Nat.cast_succ, add_mul, one_mul]
  rw [← step.2]
  by_cases he : initial B C n = ⊤
  · rw [he, R.one]
  · exact (R.lt step.1 R.top (lt_top_iff_ne_top.mpr he)).le.trans_eq R.one

theorem no_agreement (h : Separated B C) (good : ∀ i, R.good (agree B C i))
    (same : ∀ i, R.dim (agree B C i) = R.dim (agree B C 0)) :
    agree B C 0 = ⊥ := by
  by_contra hn
  have hp : 0 < R.dim (agree B C 0) := by
    rw [← R.zero]
    exact R.lt R.bot (good 0) (bot_lt_iff_ne_bot.mpr hn)
  obtain ⟨n, hn'⟩ := exists_nat_gt (1 / R.dim (agree B C 0))
  exact (not_lt_of_ge (packing B C R h good same n)) ((div_lt_iff₀ hp).mp hn')

/-- Pointwise graph preservation forces commutation. -/
theorem commutes_of_graph (T : Module.End K V)
    (hT : ∀ x y, (x, y) ∈ B.graph → (T x, T y) ∈ B.graph) (x : V) :
    B (T x) = T (B x) :=
  (show T (B x) = B (T x) from hT x (B x) rfl).symm

/-- A rank-preserving transport shifts the agreement subspaces. -/
theorem orbit_same (L : V ≃ₗ[K] V)
    (hL : ∀ x, B (L x) = L (B x))
    (shift : ∀ i x, L (C i x) = C (i + 1) (L x))
    (good : ∀ i, R.good (agree B C i))
    (pres : ∀ S, R.good S → R.dim (S.map L.toLinearMap) = R.dim S)
    (i : ℕ) : R.dim (agree B C i) = R.dim (agree B C 0) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have move : (agree B C i).map L.toLinearMap = agree B C (i + 1) := by
      ext y
      obtain ⟨x, rfl⟩ := L.surjective y
      have iff : L x ∈ agree B C (i + 1) ↔ x ∈ agree B C i := by
        rw [mem_agree, hL, ← shift, L.injective.eq_iff, mem_agree]
      rw [iff]
      constructor
      · rintro ⟨z, hz, he⟩
        obtain rfl : z = x := L.injective he
        exact hz
      · exact fun hx => ⟨x, hx, rfl⟩
    rw [← move, pres _ (good i), ih]

variable {F : Type*} [Field F]

/-- An injective list of field elements produces a separated operator family. -/
theorem field_separated (ι : F →+* Module.End K V) (a : ℕ → F)
    (ha : Function.Injective a)
    (fixes : ∀ t x y, (x, y) ∈ B.graph → (ι t x, ι t y) ∈ B.graph) :
    Separated B (fun i => ι (a i)) where
  bc i := commutes_of_graph B _ (fixes (a i))
  cc i j x := by
    change (ι (a i) * ι (a j)) x = (ι (a j) * ι (a i)) x
    rw [← map_mul, mul_comm, map_mul]
  apart i j hij x he := by
    have h : a i - a j ≠ 0 := sub_ne_zero.mpr (ha.ne (ne_of_lt hij))
    have hz : ι (a i - a j) x = 0 := by
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
      exact he
    calc
      x = (ι ((a i - a j)⁻¹) * ι (a i - a j)) x := by
        rw [← map_mul, inv_mul_cancel₀ h, map_one]
        rfl
      _ = 0 := by
        change ι ((a i - a j)⁻¹) (ι (a i - a j) x) = 0
        rw [hz, map_zero]

/-- Full separation from any observable graph. Image rank is measured in
the ambient rank extension in which the scalar and the observer graphs live.
Only a single use of rank-nullity on their difference is needed. -/
theorem orbit_rank_one (ι : F →+* Module.End K V) (a : ℕ → F)
    (ha : Function.Injective a) (L : V ≃ₗ[K] V)
    (fixes : ∀ t x y, (x, y) ∈ B.graph → (ι t x, ι t y) ∈ B.graph)
    (fixL : ∀ x y, (x, y) ∈ B.graph → (L x, L y) ∈ B.graph)
    (shift : ∀ i x, L (ι (a i) x) = ι (a (i + 1)) (L x))
    (pres : ∀ S, R.good S → R.dim (S.map L.toLinearMap) = R.dim S)
    (good : ∀ i, R.good (LinearMap.ker (B - ι (a i))))
    (image : R.good (LinearMap.range (B - ι (a 0))))
    (dim_eq : R.dim (LinearMap.range (B - ι (a 0))) +
      R.dim (LinearMap.ker (B - ι (a 0))) = 1) :
    R.dim (LinearMap.range (B - ι (a 0))) = 1 ∧ Function.Bijective (B - ι (a 0)) := by
  have hL := commutes_of_graph B L.toLinearMap fixL
  have same := orbit_same B (fun i => ι (a i)) R L hL shift good pres
  have hz : LinearMap.ker (B - ι (a 0)) = ⊥ :=
    no_agreement B _ R (field_separated B ι a ha fixes) good same
  rw [hz, R.zero, add_zero] at dim_eq
  refine ⟨dim_eq, LinearMap.ker_eq_bot.mp hz, LinearMap.range_eq_top.mp ?_⟩
  by_contra hn
  have h := R.lt image R.top (lt_top_iff_ne_top.mpr hn)
  rw [dim_eq, R.one] at h
  exact lt_irrefl _ h

#print axioms initial_disjoint
#print axioms packing
#print axioms no_agreement
#print axioms orbit_same
#print axioms field_separated
#print axioms orbit_rank_one

end Graviterra.ScalarOrbit
end
