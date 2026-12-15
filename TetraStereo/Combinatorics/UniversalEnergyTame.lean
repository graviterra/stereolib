import TetraStereo.Combinatorics.UniversalEnergyMotion
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# A positive gap in definable local minimum values

A real function on a subset of a second-countable space has at most
countably many local minimum values. Each value is the minimum on some
member of a countable basis restricted to the subset. This counts values,
even if the set of minimizing points is uncountable.

A formula varied along one real coordinate has constant truth on a short
open interval to the right of zero. The two facts preclude arbitrarily
small positive local minimum values whenever their membership is given
by such a formula. Neither compactness nor continuity is needed here.
-/
namespace TetraStereo.Combinatorics.Universal.Energy
open Set TopologicalSpace Filter
open scoped Topology

variable {α : Type} [DecidableEq α]

/-- All scalar sign tests occurring after expansion in one coordinate. -/
def tests (f : Formula α) (i : α) : Conditions α := (rows i f true).flatten

theorem holds_of_signs (f : Formula α) (ρ : α → ℝ) (i : α) {u v : ℝ}
    (h : ∀ t ∈ tests f i, sign ((UP.spec ρ t.1).eval u) = sign ((UP.spec ρ t.1).eval v)) :
    f.Holds (Function.update ρ i u) ↔ f.Holds (Function.update ρ i v) := by
  have he (x : ℝ) : f.Holds (Function.update ρ i x) ↔ accepts ρ x (rows i f true) :=
    (rows_iff i ρ x f true).symm
  rw [he,he]
  unfold accepts
  apply exists_congr
  intro ps
  apply and_congr_right
  intro hp
  unfold matchAt
  apply forall_congr'
  intro t
  apply forall_congr'
  intro ht
  rw [h t (List.mem_flatten.mpr ⟨ps,hp,ht⟩)]

theorem stable_right (f : Formula α) (ρ : α → ℝ) (i : α) :
    ∃ b : ℝ, 0 < b ∧ ∀ u ∈ Ioo 0 b, ∀ v ∈ Ioo 0 b,
      f.Holds (Function.update ρ i u) ↔ f.Holds (Function.update ρ i v) := by
  have e : ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ t ∈ tests f i,
      sign ((UP.spec ρ t.1).eval x) = UniversalIndex.plus (UP.spec ρ t.1) 0 := by
    exact (tests f i).finite_toSet.eventually_all.mpr fun t _ => UniversalIndex.near_plus _ _
  obtain ⟨b,hb,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp e
  refine ⟨b,hb,?_⟩
  intro u hu v hv
  exact holds_of_signs f ρ i fun t ht => (h hu t ht).trans (h hv t ht).symm

variable {X : Type} [TopologicalSpace X]

def minValues (K : Set X) (d : X → ℝ) :=
  {r | ∃ y ∈ K, d y = r ∧ IsLocalMinOn d K y}

variable [SecondCountableTopology X] (K : Set X) (d : X → ℝ)

theorem minValues_countable : (minValues K d).Countable := by
  obtain ⟨B,hB,_,base⟩ := exists_countable_basis X
  refine (hB.image (fun U => sInf (d '' (K ∩ U)))).mono ?_
  rintro _ ⟨y,hy,rfl,hmin⟩
  have ev : ∀ᶠ z in 𝓝 y, z ∈ K → d y ≤ d z := eventually_nhdsWithin_iff.mp hmin
  obtain ⟨U,hU,yU,sub⟩ := base.mem_nhds_iff.mp ev
  refine ⟨U,hU,IsLeast.csInf_eq ⟨⟨y,⟨hy,yU⟩,rfl⟩,?_⟩⟩
  rintro _ ⟨z,⟨hz,hzU⟩,rfl⟩
  exact sub hzU hz

theorem minValues_gap (f : Formula α) (ρ : α → ℝ) (i : α)
    (h : ∀ r, 0 < r → (r ∈ minValues K d ↔ f.Holds (Function.update ρ i r))) :
    ∃ b : ℝ, 0 < b ∧ ∀ r ∈ Ioo 0 b, r ∉ minValues K d := by
  obtain ⟨b,hb,e⟩ := stable_right f ρ i
  have dense := (minValues_countable K d).dense_compl ℝ
  obtain ⟨v,hv,he⟩ := dense.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hb)
  refine ⟨b,hb,?_⟩
  intro r hr m
  exact hv ((h v he.1).mpr ((e r hr v he).mp ((h r hr.1).mp m)))

assert_kernel_only holds_of_signs
assert_kernel_only stable_right
assert_kernel_only minValues_countable
assert_kernel_only minValues_gap

end TetraStereo.Combinatorics.Universal.Energy
