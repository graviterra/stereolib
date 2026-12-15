import TetraStereo.Combinatorics.UniversalOrbitTensorPentagon
import TetraStereo.Combinatorics.UniversalOrbitTensorRank
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The five-edge cut has continuum row rank over every field

One triangular witness per row suffices. Each finite linear relation
can be tested at the witness of its least row with nonzero coefficient.
This uses algebraic span and exact pointwise equality. It gives no
lower bound for approximation or for equality almost everywhere.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut
open Set Cardinal

theorem finite_triangular_independent {X Y : Type} [LinearOrder X]
    (S : X → Y → Prop) (K : Type) [Field K]
    (witness : ∀ i (s : Finset X), ∃ y, S i y ∧ ∀ j ∈ s, i < j → ¬ S j y) :
    LinearIndependent K (fun i => incidence S K i) := by
  classical
  apply linearIndependent_iff'.mpr
  intro s g eq i is
  by_contra ne
  let w := s.filter fun j => g j ≠ 0
  have hw : w.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨is,ne⟩⟩
  let b := w.min' hw
  have mb : b ∈ w := w.min'_mem hw
  obtain ⟨bs,bnz⟩ := Finset.mem_filter.mp mb
  obtain ⟨y,yes,no⟩ := witness b s
  have e := congrFun eq y
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul] at e
  rw [Finset.sum_eq_single_of_mem b bs] at e
  · simp [incidence,yes] at e
    exact bnz e
  intro j js jb
  by_cases z : g j = 0
  · simp [z]
  have greater : b < j :=
    lt_of_le_of_ne (w.min'_le _ (Finset.mem_filter.mpr ⟨js,z⟩)) jb.symm
  simp [incidence,no j js greater]

theorem triangular_independent {X Y : Type} [LinearOrder X]
    (S : X → Y → Prop) (K : Type) [Field K]
    (witness : ∀ i, ∃ y, S i y ∧ ∀ j, i < j → ¬ S j y) :
    LinearIndependent K (fun i => incidence S K i) := by
  apply finite_triangular_independent
  intro i _
  obtain ⟨y,yes,no⟩ := witness i
  exact ⟨y,yes,fun j _ => no j⟩

namespace Pentagon

abbrev Input := ↥(Icc (0:ℝ) (1/2))

def relation (lo hi : ℚ) (neg : Bool) (i : Input) (y : Scalar) :=
  y ∈ future (R lo hi neg) (atValue i.val)

variable {lo hi : ℚ} (h : Window lo hi) (neg : Bool) (K : Type) [Field K]

include h

theorem Window.independent :
    LinearIndependent K (fun i => incidence (relation lo hi neg) K i) := by
  apply triangular_independent
  intro i
  have hx : left.Holds (atValue i.val) := (left_iff _).mpr i.property
  obtain ⟨y,hy,r,m⟩ := h.witness hx
  refine ⟨y,m neg,?_⟩
  intro j lt
  exact h.excludes (z := atValue j.val) hx lt hy.2 r

theorem Window.rank :
    Module.rank K (Submodule.span K (range fun i => incidence (relation lo hi neg) K i)) = 𝔠 := by
  have li := h.independent neg K
  have size : #Input = 𝔠 := mk_Icc_real (by norm_num : (0:ℝ) < 1/2)
  rw [rank_span li, ← size]
  simpa using Cardinal.mk_range_eq_of_injective li.injective

theorem Window.generators {T : Type} (f : T → Scalar → K)
    (cover : ∀ i, incidence (relation lo hi neg) K i ∈ Submodule.span K (range f)) :
    𝔠 ≤ #T := by
  rw [← h.rank neg K]
  apply le_trans _ ((rank_span_le (R := K) (range f)).trans (Cardinal.mk_range_le))
  apply Submodule.rank_mono
  exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact cover i)

assert_kernel_only finite_triangular_independent
assert_kernel_only triangular_independent
assert_kernel_only Window.independent
assert_kernel_only Window.rank
assert_kernel_only Window.generators
end Pentagon
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut
