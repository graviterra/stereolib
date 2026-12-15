import TetraStereo.Combinatorics.UniversalCellEnergy
import TetraStereo.Combinatorics.UniversalCellThresholdMeter
import TetraStereo.Combinatorics.UniversalCellCoverMeter
import TetraStereo.Combinatorics.UniversalCellAlgebraicRank
import TetraStereo.Combinatorics.UniversalEnergyRingsPath

/-!
# All energy ceilings for arbitrary labelled spatial constraints

The given endpoint placements are actual coordinates. The compiler
does not pin them, quotient by symmetries, assume a bounded domain or
require an invariant energy. The same formula answers every ceiling.
-/
namespace TetraStereo.Combinatorics.Universal.Cell
open HexagonCage.Runtime Energy Work UniversalStereo Set

section
variable {α : Type} [DecidableEq α] (xs : List α) (D : Formula α) (p : Potential α)
  (x y : α → ℚ)

def spectrumM :=
  (levelFamilyM D p).next fun f =>
    motionM () xs f (fun i => .rat (x i)) (fun i => .rat (y i))

def spectrumCost :=
  levelFamilyCost D p + motionCost () xs (levelFamily D p)
    (fun i => .rat (x i)) (fun i => .rat (y i)) + 1

@[simp] theorem spectrumM_out : (spectrumM xs D p x y).out = spectrum xs D p x y := by
  simp only [spectrumM,Meter.next,levelFamilyM_out,motionM_out,spectrum]

theorem spectrumM_steps : (spectrumM xs D p x y).steps = spectrumCost xs D p x y := by
  simp only [spectrumM,Meter.next,levelFamilyM_out,levelFamilyM_steps,motionM_steps,spectrumCost]

theorem spectrum_code [Fintype α] (full : ∀ i, i ∈ xs)
    (h : (ceilings D p (realPoint x) (realPoint y)).Nonempty) :
    let H := spectrum xs D p x y
    Represents (rootCode H) (barrier D p (realPoint x) (realPoint y)) ∧
    ray (decodeRoot (rootCode H)) = {barrier D p (realPoint x) (realPoint y)} := by
  rw [← spectrum_eq xs D p x y full] at h
  have up := spectrum_up xs D p x y full
  have hb := spectrum_bdd xs D p x y full
  simp only [barrier,← spectrum_eq xs D p x y full]
  exact ⟨rootCode_spec _ up h hb,rootCode_roundtrip _ up h hb⟩

end

variable {I : Type} [DecidableEq I] (atoms : List I) (cs : List (Constraint I))
  (p : Potential (UniversalStereo.Coord I)) (x y : UniversalStereo.Coord I → ℚ)

def ringSpectrumM :=
  ((stereoVarsM atoms).both (stereoCompileM atoms cs) Prod.mk).next
    fun d => spectrumM d.1 d.2 p x y

def ringCost :=
  1 + atoms.length * 11 + (stereoCompileM atoms cs).steps + 1 +
    spectrumCost (coordinates atoms) (UniversalStereo.compile atoms cs) p x y + 1

def ringPathM (a : ℚ) :=
  (ringSpectrumM atoms cs p x y).next (checkM (fun _ => a))

def ringReportM := (ringSpectrumM atoms cs p x y).next reportM

def levels := {a : ℝ | JoinedIn
  {z | Realizes cs (decode z) ∧ p.Defined z ∧ p.val z ≤ a} (realPoint x) (realPoint y)}

@[simp] theorem ringSpectrumM_out :
    (ringSpectrumM atoms cs p x y).out =
      spectrum (coordinates atoms) (UniversalStereo.compile atoms cs) p x y := by
  simp only [ringSpectrumM,Meter.next,Meter.both,stereoVarsM_out,stereoCompileM_out,spectrumM_out]

theorem ringSpectrumM_steps : (ringSpectrumM atoms cs p x y).steps = ringCost atoms cs p x y := by
  simp only [ringSpectrumM,Meter.next,Meter.both,stereoVarsM_out,stereoCompileM_out,
    stereoVarsM_steps,spectrumM_steps,ringCost]

variable [Fintype I] (full : ∀ i, i ∈ atoms)
include full

theorem ringSpectrumM_spec : ray (ringSpectrumM atoms cs p x y).out = levels cs p x y := by
  rw [ringSpectrumM_out,spectrum_eq _ _ _ _ _ (covers_coordinates atoms full)]
  have he (a : ℝ) : below (UniversalStereo.compile atoms cs) p a =
      {z | Realizes cs (decode z) ∧ p.Defined z ∧ p.val z ≤ a} := by
    ext z
    simp only [below,region,allowed,mem_setOf_eq,compile_iff atoms cs z full,and_assoc]
  simp only [ceilings,levels,he]

theorem ringPathM_spec (a : ℚ) :
    let H := (ringSpectrumM atoms cs p x y).out
    let t := ringPathM atoms cs p x y a
    (t.out = true ↔ (a : ℝ) ∈ levels cs p x y) ∧
      t.steps = ringCost atoms cs p x y + formulaNodes H + 1 := by
  simp only [ringPathM,Meter.next,checkM_out,Formula.check_iff,checkM_steps,ringSpectrumM_steps]
  rw [← ringSpectrumM_spec atoms cs p x y full]
  exact ⟨Iff.rfl,trivial⟩

theorem ringReportM_spec :
    let H := (ringSpectrumM atoms cs p x y).out
    let t := ringReportM atoms cs p x y
    let S := levels cs p x y
    (t.out.1 = .unreachable ↔ S = ∅) ∧
    (t.out.1 = .attained ↔ S = Ici (sInf S)) ∧
    (t.out.1 = .unattained ↔ S = Ioi (sInf S)) ∧
    (∀ a, a ∈ ray t.out.2 ↔ S.Nonempty ∧ a = sInf S) ∧
    t.steps = ringCost atoms cs p x y + reportCost H + 1 := by
  have h := spectrum_cases (coordinates atoms) (UniversalStereo.compile atoms cs) p x y
    (covers_coordinates atoms full)
  simp only [ringReportM,Meter.next,reportM_out,ringSpectrumM_steps,reportM_steps]
  rw [← ringSpectrumM_spec atoms cs p x y full,ringSpectrumM_out,
    spectrum_eq _ _ _ _ _ (covers_coordinates atoms full)]
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,trivial⟩

assert_kernel_only spectrum_code
assert_kernel_only ringSpectrumM_spec
assert_kernel_only ringSpectrumM_steps
assert_kernel_only ringPathM_spec
assert_kernel_only ringReportM_spec
end TetraStereo.Combinatorics.Universal.Cell
