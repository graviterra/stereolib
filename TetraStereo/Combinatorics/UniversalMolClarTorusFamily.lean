import TetraStereo.Combinatorics.UniversalMolClarTorusClar
import TetraStereo.Combinatorics.UniversalMolClarTorusConnected
import TetraStereo.Combinatorics.UniversalMolClarTorusSize
import TetraStereo.Combinatorics.UniversalMolClarTorusWalsh
import TetraStereo.Combinatorics.UniversalMolClarTorusOriginal

/-! # Exponential tori on a family of solid hexagonal graphs

The same connected graph has a sharp finite local-X/Z readout bound
and a particular common-axis table whose entire singlet fiber admits
an exact description. Pure rays are rank-one density matrices. The mixed
description is a linear, rank-preserving image of the correlation body.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
open Quantum
open Quantum.Spectral (density)
open Relation

def Frame (h : ℕ) {J : Type*} [DecidableEq J] (f : J → State h → ℂ) :=
  (∀ i, Support.Invariant (f i) ∧ SameZ (vector (uniform h)) (vector (f i))) ∧
  ∀ i j, form (f i) (f j) eye = if i = j then 1 else 0

theorem walsh_frame (h : ℕ) : Frame h (fun s => superpose (walsh s)) :=
  ⟨fun s => pure_table.mpr ⟨_,walsh_moduli s,rfl⟩,walsh_inner⟩

theorem family (h : ℕ) (pos : 0 < h) :
    Hex.Solid (chart h) (cells h) ∧
    (∀ v w, EqvGen (Support.graph (edge h)) v w) ∧
    (∀ d v w, v ≠ d → w ≠ d →
      EqvGen (fun x y => x ≠ d ∧ y ≠ d ∧ Support.graph (edge h) x y) v w) ∧
    Fintype.card (Sites (Idx h)) = 50*h ∧
    Fintype.card (Hex.Edge (edge h)) = 66*h+2*(h-1) ∧
    (cells h).card = 17*h+(h-1) ∧
    ClarNumber (edge h) (7*h) ∧ Sharp (edge h) (7*h) ∧
    Support.Drawn (edge h) (vector (uniform h)) ∧
    energy (vector (uniform h)) = 1 ∧ Support.Invariant (uniform h) ∧
    Nonempty (Parameters h ≃ₜ pureSet (flat h)) ∧
    Fintype.card (Free h) = 2^h - 1 ∧
    Nat.card (realSet h) = 2^(2^h-1) ∧
    Fintype.card (Label h) = 2^h ∧
    Frame h (fun s => superpose (walsh s)) ∧
    (∀ s : Label h, density (vector (superpose (walsh s))) ∈ realSet h) ∧
    (∀ n (f : Fin n → State h → ℂ), Frame h f → n ≤ 2^h) ∧
    Set.BijOn (fromCorrelation h) (correlation h) (mixedSet (vector (flat h))) ∧
    ∀ M, (fromCorrelation h M).rank = M.rank := by
  refine ⟨solid h,connected,after_deletion,sites h,edge_count h,cell_count h,clar h,sharp h pos,
    ?_,uniform_unit h,uniform_singlet h,⟨uniformTorus h⟩,free_count h,real_count h,label_count h,
    walsh_frame h,walsh_member,?_,correlation_fiber h,correlation_rank⟩
  · rw [uniform,← prepare_pure]
    exact prepare_member _
  · intro n f m
    simpa only [Fintype.card_fin] using maximal f m.1 m.2

assert_kernel_only family
end
end TetraStereo.Clar.Torus
