import TetraStereo.Combinatorics.UniversalMolClarTorusPure
import Mathlib.Analysis.Convex.Extreme

/-! # Convex geometry of the singlet fiber

The coefficient diagonal can be read from a table even when some
code labels have zero weight. The physical embedding preserves and
reflects extremality.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
open Quantum
open Quantum.Spectral (density density_apply density_rank_le)
open scoped Matrix ComplexOrder
variable {h : ℕ} {w : Label h → ℂ}

abbrev Active (w : Label h → ℂ) := {s : Label h // w s ≠ 0}
abbrev count (w : Label h → ℂ) := Fintype.card (Active w)
abbrev body (w : Label h → ℂ) := fixedDiag (diagonal (vector w))
abbrev mixed (w : Label h → ℂ) := mixedSet (vector w)

theorem count_flat (h : ℕ) : count (flat h) = 2^h := by
  unfold count Active
  rw [Fintype.card_subtype]
  simp [flat_ne]

theorem diag_entry (w : Label h → ℂ) (s : Label h) :
    diagonal (vector w) s = (Complex.normSq (w s) : ℂ) := by
  rw [diagonal,ray_entry,Complex.normSq_eq_conj_mul_self]

theorem body_convex (w : Label h → ℂ) : Convex ℝ (body w) := by
  rintro A ⟨m,p⟩ B ⟨n,q⟩ a b ha hb e
  refine ⟨(m.smul ha).add (n.smul hb),fun s => ?_⟩
  rw [Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,p,q,← add_smul,e,one_smul]

theorem embed_body (w : Label h → ℂ) : embed h '' body w = mixed w :=
  (embed_onto _).image_eq

theorem mixed_convex (w : Label h → ℂ) : Convex ℝ (mixed w) := by
  rw [← embed_body]
  exact (body_convex w).linear_image ((embed h).restrictScalars ℝ)

theorem extreme_iff (M : Matrix (Label h) (Label h) ℂ) :
    embed h M ∈ (mixed w).extremePoints ℝ ↔ M ∈ (body w).extremePoints ℝ := by
  have escale (t : ℝ) (A : Matrix (Label h) (Label h) ℂ) :
      embed h (t • A) = t • embed h A := ((embed h).restrictScalars ℝ).map_smul t A
  rw [← embed_body]
  constructor
  · rintro ⟨⟨A,a,e⟩,p⟩
    refine ⟨embed_injective _ e ▸ a,?_⟩
    rintro X x Y y ⟨u,v,hu,hv,c,z⟩
    exact embed_injective _ (p ⟨X,x,rfl⟩ ⟨Y,y,rfl⟩ ⟨u,v,hu,hv,c,
      by rw [← escale,← escale,← map_add,z]⟩)
  rintro ⟨m,p⟩
  refine ⟨⟨M,m,rfl⟩,?_⟩
  rintro _ ⟨X,x,rfl⟩ _ ⟨Y,y,rfl⟩ ⟨u,v,hu,hv,c,z⟩
  rw [← escale,← escale,← map_add] at z
  exact congrArg (embed h) (p x y ⟨u,v,hu,hv,c,embed_injective _ z⟩)

theorem pure_in_mixed : pureSet w ⊆ mixed w := by
  rintro _ ⟨f,a,b,rfl⟩
  exact ⟨_,vector f,Support.total_vector.mpr a,by rwa [prepare_pure],rfl⟩

theorem rank_gap {M} (e : M ∈ (mixed w).extremePoints ℝ) (r : 1 < M.rank) :
    M ∉ convexHull ℝ (pureSet w) := by
  intro m
  have sub : convexHull ℝ (pureSet w) ⊆ mixed w :=
    convexHull_min pure_in_mixed (mixed_convex w)
  have y : M ∈ (convexHull ℝ (pureSet w)).extremePoints ℝ :=
    inter_extremePoints_subset_extremePoints_of_subset sub ⟨m,e⟩
  obtain ⟨f,_,_,rfl⟩ := extremePoints_convexHull_subset y
  exact not_le.mpr r (density_rank_le (vector f))

assert_kernel_only mixed_convex
assert_kernel_only extreme_iff
assert_kernel_only rank_gap
end
end TetraStereo.Clar.Torus
