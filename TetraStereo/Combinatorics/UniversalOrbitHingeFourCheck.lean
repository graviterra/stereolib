import TetraStereo.Combinatorics.UniversalOrbitHingeFourThreshold
import TetraStereo.Combinatorics.UniversalOrbitGeometryMirror
import TetraStereo.Combinatorics.HexagonRuntimeMeter

/-!
# Fast bypass decision for four independent rational windows

The eager meter counts four nonnegativity comparisons, three conjunctions,
four positivity indicators, three additions, a threshold comparison and
a final conjunction. Invalid negative widths define empty domains.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge.Four
open UniversalStereo HexagonCage.Runtime

def request (e : Width) := compile (List.finRange 4) (rules e)

theorem valid_of_mem {ρ : Config} {e : Width} (h : ρ ∈ room e) : e.Valid := by
  obtain ⟨_,a,b,c,d⟩ := in_room.mp h
  have valid {r : ℚ} {x : ℝ} (h : |x| ≤ r) : 0 ≤ r := by
    exact_mod_cast (abs_nonneg _).trans h
  exact ⟨valid a,valid b,valid c,valid d⟩

theorem occurs_iff (e : Width) :
    Mirror.occurs (List.finRange 4) mark (request e) .bypass = true ↔ e.Valid ∧ e.Three := by
  rw [Mirror.occurs_iff _ _ _ (fun i => List.mem_finRange i)]
  constructor
  · rintro ⟨ρ,h,b⟩
    exact ⟨valid_of_mem h,necessary (ρ := ρ) b⟩
  rintro ⟨v,h⟩
  obtain ⟨ρ,b⟩ := (threshold v).mpr h
  obtain ⟨σ,l,path⟩ := b
  exact ⟨ρ,path.source_mem.1,σ,l,path⟩

private def bit (t : ℚ) : Meter ℕ := unitOp (if 0 < t then 1 else 0)

def supportM (e : Width) : Meter Bool :=
  (((bit e.a).both (bit e.b) (· + ·)).both
    ((bit e.c).both (bit e.d) (· + ·)) (· + ·)).localOp (fun n => decide (3 ≤ n))

def checkM (e : Width) : Meter Bool :=
  let valid := fun t : ℚ => unitOp (decide (0 ≤ t))
  (((valid e.a).and (valid e.b)).and ((valid e.c).and (valid e.d))).and (supportM e)

theorem supportM_spec (e : Width) :
    ((supportM e).out = true ↔ e.Three) ∧ (supportM e).steps = 8 := by
  refine ⟨?_,rfl⟩
  simp only [supportM,bit,Meter.localOp,Meter.both,unitOp,decide_eq_true_eq,Width.Three]
  split_ifs <;> simp_all

theorem checkM_spec (e : Width) :
    (checkM e).out = Mirror.occurs (List.finRange 4) mark (request e) .bypass ∧
    (checkM e).steps = 16 := by
  refine ⟨?_,rfl⟩
  apply Bool.eq_iff_iff.mpr
  rw [occurs_iff]
  simp only [checkM,Meter.and,Meter.both,unitOp,Bool.and_eq_true,decide_eq_true_eq,
    (supportM_spec e).1,Width.Valid,and_assoc]

private def mask (n : ℕ) (δ : ℚ) : Width :=
  let read := fun j => if n.testBit j then δ else 0
  ⟨read 0,read 1,read 2,read 3⟩

#guard ((List.range 16).filter fun n => (checkM (mask n 1)).out) == [7,11,13,14,15]
#guard ((List.range 16).filter fun n => (checkM (mask n (1/10^100))).out) == [7,11,13,14,15]
#guard !(checkM ⟨0,0,1,1⟩).out
#guard (checkM ⟨0,1/10^100,1/100,2⟩).out
#guard !(checkM ⟨-1/10^100,1/10^100,1/100,2⟩).out

assert_kernel_only valid_of_mem
assert_kernel_only occurs_iff
assert_kernel_only supportM_spec
assert_kernel_only checkM_spec
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge.Four
