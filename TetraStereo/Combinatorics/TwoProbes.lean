import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import TetraStereo.KernelOnly

/-! # Two common probes for finitely many linear families

The first functional makes every nonzero map visible somewhere.
Its pullback kernel for each such map has dimension at most one.
The second functional detects every map that is nonzero on any of
these kernels. The same pair works across the entire finite collection.
The target space can have arbitrary dimension.
-/

namespace TetraStereo.Combinatorics.TwoProbes

open Module

variable {I D V : Type*} [Finite I] [AddCommGroup D] [Module ℝ D]
  [AddCommGroup V] [Module ℝ V]

/-- Choose one functional simultaneously nonzero somewhere on each
nonzero restriction. Zero restrictions impose no condition. -/
private theorem detect (f : I → D →ₗ[ℝ] V) (U : I → Submodule ℝ D) :
    ∃ a : V →ₗ[ℝ] ℝ, ∀ i, (∃ x ∈ U i, f i x ≠ 0) → ∃ y ∈ U i, a (f i y) ≠ 0 := by
  classical
  let J := {i : I // ∃ x ∈ U i, f i x ≠ 0}
  have members (j : J) : ∃ x ∈ U j.val, f j.val x ≠ 0 := j.property
  choose x hx nonzero using members
  obtain ⟨a, good⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun j : J => f j.val (x j)) nonzero
  exact ⟨a, fun i h => ⟨x ⟨i, h⟩, hx ⟨i, h⟩, good ⟨i, h⟩⟩⟩

/-- Even different members of the collection may be tested by the
first and second probe at the same parameter. -/
theorem common_probes [FiniteDimensional ℝ D] (dim : finrank ℝ D ≤ 2)
    (f : I → D →ₗ[ℝ] V) :
    ∃ a b : V →ₗ[ℝ] ℝ, ∀ i j x, a (f i x) = 0 → b (f j x) = 0 →
      f i x = 0 ∨ f j x = 0 := by
  obtain ⟨a, first⟩ := detect f (fun _ => ⊤)
  let K := fun i => LinearMap.ker (a.comp (f i))
  obtain ⟨b, second⟩ := detect (fun ij : I × I => f ij.2) (fun ij => K ij.1)
  refine ⟨a, b, ?_⟩
  intro i j x ha hb
  by_contra! bad
  obtain ⟨u, _, seen⟩ := first i ⟨x, Submodule.mem_top, bad.1⟩
  have proper : K i ≠ ⊤ := by
    intro eq
    have mem : u ∈ K i := eq.symm ▸ Submodule.mem_top
    exact seen (LinearMap.mem_ker.mp mem)
  have hx : x ∈ K i := ha
  have ne : x ≠ 0 := fun h => bad.1 (by rw [h, map_zero])
  have line : Submodule.span ℝ {x} = K i := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)
    · rw [finrank_span_singleton ne]
      have lt := Submodule.finrank_lt proper
      omega
  obtain ⟨y, hy, visible⟩ := second (i, j) ⟨x, hx, bad.2⟩
  change y ∈ K i at hy
  rw [← line] at hy
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hy
  change b (f j (t • x)) ≠ 0 at visible
  exact visible (by rw [map_smul, map_smul, hb, smul_zero])

/-- On a two-dimensional parameter space, two probes suffice for all
pairs, including maps of deficient rank and zero maps. -/
theorem two_probes (dim : finrank ℝ D = 2) (p q : I → D →ₗ[ℝ] V) :
    ∃ a b : V →ₗ[ℝ] ℝ, ∀ i x,
      ((a (p i x) = 0 ∨ a (q i x) = 0) ∧ (b (p i x) = 0 ∨ b (q i x) = 0)) →
        p i x = 0 ∨ q i x = 0 := by
  haveI : FiniteDimensional ℝ D := .of_finrank_eq_succ dim
  let f := fun t : I × Bool => if t.2 then p t.1 else q t.1
  obtain ⟨a, b, good⟩ := common_probes dim.le f
  refine ⟨a, b, ?_⟩
  rintro i x ⟨ap | aq, bp | bq⟩
  · exact Or.inl (Or.elim (good (i, true) (i, true) x ap bp) id id)
  · exact good (i, true) (i, false) x ap bq
  · exact (good (i, false) (i, true) x aq bp).symm
  · exact Or.inr (Or.elim (good (i, false) (i, false) x aq bq) id id)

private theorem probe_eq (a : V →ₗ[ℝ] ℝ) (u v : V) :
    a (u + v) ^ 2 = a (u - v) ^ 2 ↔ a u = 0 ∨ a v = 0 := by
  rw [map_add, map_sub, sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro (h | h)
    · right
      linarith
    · left
      linarith
  · rintro (h | h)
    · right
      linarith
    · left
      linarith

/-- Equal squared probe readings on the sum and difference force those
vectors to agree up to one global sign. -/
theorem squared_probes (dim : finrank ℝ D = 2) (p q : I → D →ₗ[ℝ] V) :
    ∃ a b : V →ₗ[ℝ] ℝ, ∀ i x,
      a (p i x + q i x) ^ 2 = a (p i x - q i x) ^ 2 →
      b (p i x + q i x) ^ 2 = b (p i x - q i x) ^ 2 →
      p i x - q i x = p i x + q i x ∨ p i x - q i x = -(p i x + q i x) := by
  obtain ⟨a, b, good⟩ := two_probes dim p q
  refine ⟨a, b, ?_⟩
  intro i x ha hb
  rcases good i x ⟨(probe_eq a _ _).mp ha, (probe_eq b _ _).mp hb⟩ with hp | hq
  · right
    simp [hp]
  · left
    simp [hq]

/-- For the pair of identity maps any single probe misses a nonzero
parameter, so the general two-probe bound is sharp. -/
theorem one_probe_fails (dim : finrank ℝ D = 2) (a : D →ₗ[ℝ] ℝ) :
    ∃ x, x ≠ 0 ∧ a x = 0 := by
  by_contra! missed
  have inj : Function.Injective a := by
    intro x y eq
    by_contra ne
    exact missed (x - y) (sub_ne_zero.mpr ne) (by rw [map_sub, eq, sub_self])
  have le := LinearMap.finrank_le_finrank_of_injective inj
  rw [dim, Module.finrank_self] at le
  omega

assert_kernel_only TetraStereo.Combinatorics.TwoProbes.common_probes
assert_kernel_only TetraStereo.Combinatorics.TwoProbes.two_probes
assert_kernel_only TetraStereo.Combinatorics.TwoProbes.squared_probes
assert_kernel_only TetraStereo.Combinatorics.TwoProbes.one_probe_fails

end TetraStereo.Combinatorics.TwoProbes
