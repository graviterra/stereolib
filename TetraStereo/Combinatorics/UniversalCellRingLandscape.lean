import TetraStereo.Combinatorics.UniversalCellRings
import TetraStereo.Combinatorics.UniversalCellLandscapeMeter
import TetraStereo.Combinatorics.UniversalCellDecode
import TetraStereo.Combinatorics.UniversalCellRises
import TetraStereo.Combinatorics.UniversalCellMergesSharp

/-!
# Endpoint-independent and endpoint-specific ring computations

The first routine takes no endpoints. It returns the exact predicate
for strict merger heights and a nonzero polynomial containing them as
roots. The second accepts rational endpoint coordinates and returns a
root code only when the spectrum is nonempty, including open rays.
-/
namespace TetraStereo.Combinatorics.Universal.Cell
open HexagonCage.Runtime Energy Work UniversalStereo Set Polynomial

variable {I : Type} [DecidableEq I] (atoms : List I) (cs : List (Constraint I))
  (p : Potential (UniversalStereo.Coord I))

def spatial (a : ℝ) :=
  {z | Realizes cs (decode z) ∧ p.Defined z ∧ p.val z ≤ a}

def ringHeightsM :=
  ((stereoVarsM atoms).both (stereoCompileM atoms cs) Prod.mk).next
    fun d => heightsM d.1 d.2 p

def landscapeCost :=
  1 + atoms.length * 11 + (stereoCompileM atoms cs).steps + 1 +
    heightsCost (coordinates atoms) (UniversalStereo.compile atoms cs) p + 1

variable (x y : UniversalStereo.Coord I → ℚ)

def ringCodeM :=
  (ringSpectrumM atoms cs p x y).next fun H =>
    (decideSatM [()] H).next fun nonempty =>
      if nonempty then (rootCodeM H).localOp some else unitOp none

def codeCost :=
  let H := (ringSpectrumM atoms cs p x y).out
  ringCost atoms cs p x y +
    (work [()] H + (if decideSat [()] H then rootCodeCost H + 1 else 1) + 1) + 1

theorem ringCodeM_steps : (ringCodeM atoms cs p x y).steps = codeCost atoms cs p x y := by
  simp only [ringCodeM,Meter.next,ringSpectrumM_steps,decideSatM_out,decideSatM_steps,codeCost]
  split <;> simp only [Meter.localOp,rootCodeM_steps,unitOp]

variable [Fintype I] (full : ∀ i, i ∈ atoms)
include full

theorem ringCodeM_spec :
    let S := levels cs p x y
    match (ringCodeM atoms cs p x y).out with
    | none => S = ∅
    | some c => S.Nonempty ∧ Represents c (sInf S) ∧ ray (decodeRootM c).out = {sInf S} := by
  have he := ringSpectrumM_spec atoms cs p x y full
  by_cases h : decideSat [()] (ringSpectrumM atoms cs p x y).out = true
  · simp only [ringCodeM,Meter.next,decideSatM_out,h,↓reduceIte,Meter.localOp,rootCodeM_out,
      decodeRootM_out]
    rw [ringSpectrumM_out]
    rw [unit_sat_iff,he] at h
    rw [ringSpectrumM_out,spectrum_eq _ _ _ _ _ (covers_coordinates _ full)] at he
    rw [← he] at h ⊢
    exact ⟨h,spectrum_code _ _ _ _ _ (covers_coordinates _ full) h⟩
  simp only [ringCodeM,Meter.next,decideSatM_out,h,unitOp]
  rw [unit_sat_iff,he] at h
  exact not_nonempty_iff_eq_empty.mp h

theorem ringHeightsM_spec :
    let t := ringHeightsM atoms cs p
    let J := jumps (spatial cs p)
    ray t.out.1 = J ∧ J.Finite ∧ J.ncard ≤ cutBound () t.out.1 ∧
      readCoeffs t.out.2 ≠ 0 ∧ ∀ m ∈ J, aeval m (readCoeffs t.out.2) = 0 ∧ IsAlgebraic ℚ m := by
  have e : spatial cs p = below (UniversalStereo.compile atoms cs) p := by
    funext a
    ext z
    simp only [spatial,below,region,allowed,mem_setOf_eq,compile_iff atoms cs z full,and_assoc]
  have h := finite_landscape (UniversalStereo.compile atoms cs) p
    (coordinates atoms) (covers_coordinates atoms full)
  simp only [ringHeightsM,Meter.next,Meter.both,stereoVarsM_out,stereoCompileM_out,heightsM_out,e,
    ← heights_eq _ _ _ (covers_coordinates atoms full)]
  exact ⟨trivial,h.1,h.2.1,h.2.2.1,h.2.2.2.2⟩

omit [Fintype I] full in
theorem ringHeightsM_steps : (ringHeightsM atoms cs p).steps = landscapeCost atoms cs p := by
  simp only [ringHeightsM,Meter.next,Meter.both,stereoVarsM_out,stereoCompileM_out,
    stereoVarsM_steps,heightsM_steps,landscapeCost]

assert_kernel_only ringCodeM_steps
assert_kernel_only ringCodeM_spec
assert_kernel_only ringHeightsM_steps
assert_kernel_only ringHeightsM_spec
end TetraStereo.Combinatorics.Universal.Cell
