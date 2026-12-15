import TetraStereo.Combinatorics.UniversalHingeFiveSharp
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.FinRange

/-!
# The ten pairs of the once-subdivided complete graph

Each listed pair has one private bridge. The ten pair distances constrain
the cosines at the bridges. There is no extra angle test at a junction.
-/
namespace TetraStereo.Combinatorics.Universal.Hinge.Five
open HexagonStrip
noncomputable section

def ten : List (Fin 5 × Fin 5) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

theorem ten_nodup : ten.Nodup := by decide +kernel

theorem ten_iff : ∀ i j, (i,j) ∈ ten ↔ i < j := by decide +kernel

def pairs (x : Fin 5 → V) : List (V × V) := ten.map (fun e => (x e.1,x e.2))

theorem pairs_mem (x : Fin 5 → V) (i j : Fin 5) (h : i < j) :
    (x i,x j) ∈ pairs x := List.mem_map.mpr ⟨(i,j),(ten_iff i j).mpr h,rfl⟩

theorem pairs_ex {x : Fin 5 → V} {e : V × V} (h : e ∈ pairs x) :
    ∃ i j : Fin 5, i < j ∧ e = (x i,x j) := by
  obtain ⟨⟨i,j⟩,mem,rfl⟩ := List.mem_map.mp h
  exact ⟨i,j,(ten_iff i j).mp mem,rfl⟩

def Limits (δ : ℝ) (e : V × V) :=
  8/3 - 2*δ ≤ ‖e.1-e.2‖^2 ∧ ‖e.1-e.2‖^2 ≤ 8/3 + 2*δ

def Fits (δ : ℝ) (x : Fin 5 → V) (xs : List V) :=
  List.Forall₂ (fun e m => Bridge e.1 e.2 m δ) (pairs x) xs

theorem fits_iff {δ : ℝ} {x : Fin 5 → V} {xs : List V} :
    Fits δ x xs ↔ (∀ e ∈ pairs x, Limits δ e) ∧
      List.Forall₂ (fun e m => ‖m-e.1‖ = 1 ∧ ‖m-e.2‖ = 1) (pairs x) xs := by
  rw [Fits,← List.forall₂_and_left]
  constructor
  · apply List.Forall₂.imp
    intro e m h
    exact ⟨(bridge_range h.1 h.2.1).mp h, (norm_sub_rev _ _).trans h.1,
      (norm_sub_rev _ _).trans h.2.1⟩
  apply List.Forall₂.imp
  rintro e m ⟨h,a,b⟩
  exact (bridge_range ((norm_sub_rev _ _).trans a) ((norm_sub_rev _ _).trans b)).mpr h

theorem Fits.length {δ : ℝ} {x : Fin 5 → V} {xs : List V} (h : Fits δ x xs) :
    xs.length = 10 := by
  rw [← List.Forall₂.length_eq h,pairs,List.length_map]
  rfl

theorem Fits.lower {δ : ℝ} {x : Fin 5 → V} {xs : List V} (h : Fits δ x xs) :
    20/57 ≤ δ := by
  have ok := (fits_iff.mp h).1
  have g : 12*(8/3 - 2*δ) ≤ 7*(8/3 + 2*δ) := by
    apply diameter x
    intro i j ne
    rcases ne.lt_or_gt with h|h
    · exact ok (x i,x j) (pairs_mem x i j h)
    rw [norm_sub_rev]
    exact ok (x j,x i) (pairs_mem x j i h)
  linarith

theorem junctions_limits {δ : ℝ} (h : 20/57 ≤ δ) :
    ∀ e ∈ pairs junctions, Limits δ e := by
  intro e mem
  obtain ⟨i,j,lt,rfl⟩ := pairs_ex mem
  obtain ⟨a,b⟩ := junctions_range i j lt.ne
  change 8/3-2*δ ≤ ‖junctions i-junctions j‖^2 ∧ ‖junctions i-junctions j‖^2 ≤ 8/3+2*δ
  constructor <;> linarith

assert_kernel_only ten_nodup
assert_kernel_only ten_iff
assert_kernel_only pairs_mem
assert_kernel_only pairs_ex
assert_kernel_only fits_iff
assert_kernel_only Fits.length
assert_kernel_only Fits.lower
assert_kernel_only junctions_limits
end
end TetraStereo.Combinatorics.Universal.Hinge.Five
