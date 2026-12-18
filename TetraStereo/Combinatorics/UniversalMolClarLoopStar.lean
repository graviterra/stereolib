import TetraStereo.Combinatorics.UniversalMolClarLoopProjector
import TetraStereo.Combinatorics.UniversalMolClarLoopStarOffset
import TetraStereo.Combinatorics.UniversalMolClarLoopStarPatch

/-! # Exact Pauli sensitivity and active-word counts

The phases 1 and i differ in both coordinates. A word distinguishes
them precisely when it distinguishes some pair of unit phases.
In the fifty-spin example, exactly 15/128 of all Pauli words do so.
-/
namespace TetraStereo.Clar.Star
open Finset Equiv Quantum Inertia Letter
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] {P Q R : Perm I}

def Detects (P Q R : Perm I) (w : Quantum.Word (Sites I)) :=
  ∃ u v : ℂ, u * conj u = 1 ∧ v * conj v = 1 ∧ signal P Q R u w ≠ signal P Q R v w

theorem Coincident.one_i (h : Coincident P Q R) (w : Quantum.Word (Sites I)) :
    gap P Q R 1 Complex.I w = if Active P Q R w then slope P Q R else 0 := by
  rw [h.gap_formula (by simp) (by simp)]
  norm_num

theorem Coincident.detects_iff (h : Coincident P Q R) (w : Quantum.Word (Sites I)) :
    Detects P Q R w ↔ Active P Q R w := by
  constructor
  · rintro ⟨u,v,hu,hv,ne⟩
    by_contra n
    have g := h.gap_formula hu hv w
    rw [if_neg n,gap,norm_eq_zero,sub_eq_zero] at g
    exact ne g
  intro a
  refine ⟨1,Complex.I,by simp,by simp,?_⟩
  intro e
  have k := h.one_i w
  rw [gap,e,sub_self,norm_zero,if_pos a] at k
  exact (slope_pos P Q R).ne k

theorem Coincident.detects_count (h : Coincident P Q R) :
    (univ.filter (Detects P Q R)).card =
      countActive P Q R true + countActive P Q R false := by
  simp only [countActive]
  rw [← card_union_of_disjoint]
  · congr 1
    ext w
    cases e : sector w <;> simp [h.detects_iff,e]
  rw [disjoint_left]
  intro w ht hf
  exact Bool.false_ne_true.symm ((mem_filter.mp ht).2.2.symm.trans (mem_filter.mp hf).2.2)

theorem Coincident.total_active (h : Coincident P Q R) :
    ((univ.filter (Detects P Q R)).card : ℝ) =
      (2:ℝ)^Fintype.card (Sites I) * (1 - overlap Q R) / (2 * (overlap P Q)^2) := by
  rw [h.detects_count,Nat.cast_add,h.count_formula,h.count_formula]
  ring

assert_kernel_only Coincident.detects_iff
assert_kernel_only Coincident.total_active
end
end TetraStereo.Clar.Star

namespace TetraStereo.Clar.Circle
open Finset Quantum Inertia Letter
open scoped Classical ComplexConjugate
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

theorem star_overlap_qr : Star.overlap qStar rStar = (16:ℝ)⁻¹ := by
  have h := collision.mass_formula
  rw [star_mass] at h
  linear_combination h / 2

theorem per_sector (b : Bool) : Star.countActive pStar qStar rStar b = 15 * 2^92 := by
  have h := collision.count_formula b
  rw [star_overlap,star_overlap_qr] at h
  have e : (Star.countActive pStar qStar rStar b : ℝ) = 15 * 2^92 := by
    rw [h]
    norm_num [Sites,Site]
  exact_mod_cast e

def separates (w : Quantum.Word Position) :=
  ∃ u v : ℂ, u * conj u = 1 ∧ v * conj v = 1 ∧ moment u w ≠ moment v w

theorem sensitive_words : (univ.filter separates).card = 15 * 2^93 := by
  have e : separates = Star.Detects pStar qStar rStar := by
    funext w
    simp only [separates,Star.Detects,Star.signal,moment,star_ensemble]
  have m : (univ.filter separates) = univ.filter (Star.Detects pStar qStar rStar) := by
    ext w
    simp [e]
  rw [m,collision.detects_count,per_sector,per_sector]
  norm_num

theorem fraction : ((univ.filter separates).card : ℝ) / Fintype.card (Quantum.Word Position) =
    15/128 := by
  rw [sensitive_words]
  have letters : Fintype.card Letter = 4 := by decide
  norm_num [Quantum.Word,Position,Sites,Site,letters]

theorem star_unlinked : ¬Star.Linked pStar qStar rStar 8 := by
  intro h
  have r : Star.accepts rStar (Star.pairRow qStar 5) := by
    unfold Star.accepts fits
    decide +kernel
  have m := h _ (Star.pair_fits _ _) r
  exact (by decide +kernel :
    Star.pairRow qStar 5 (.inl (pStar 8)) ≠ Star.pairRow qStar 5 (.inl (rStar 8))) m

def starTest (b : Bool) := Star.test pStar qStar rStar 8 b

theorem star_moments {u : ℂ} (hu : u * conj u = 1) :
    moment u (starTest false) = (u.im : ℂ) / (23 * 2^19) ∧
    moment u (starTest true) = -(u.re : ℂ) / (23 * 2^19) := by
  have a := star_site.xyz hu
  have b := star_site.xxzz_exact hu
  rw [Star.offset,if_neg star_unlinked] at b
  rw [Star.signal,star_ensemble,star_slope] at a b
  rw [moment,moment,starTest,starTest,a,b]
  norm_num
  constructor <;> ring

assert_kernel_only per_sector
assert_kernel_only sensitive_words
assert_kernel_only fraction
assert_kernel_only star_moments
end
end TetraStereo.Clar.Circle
