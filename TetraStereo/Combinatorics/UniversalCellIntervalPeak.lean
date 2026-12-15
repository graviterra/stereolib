import TetraStereo.Combinatorics.UniversalCellInterval

/-!
# Exact scalar spectra from a proposed rational peak value

The two elimination problems below have rational coefficients. No
location of the maximum is supplied. An endpoint, an irrational point,
or a whole interval may realize it. If the proposal fails, the full
free-ceiling elimination still returns the correct spectrum.
-/

namespace TetraStereo.Combinatorics.Universal.Cell

open Energy Set HexagonCage.Runtime Work

variable (D : Formula Unit) (p : Expr Unit) (x y m : ℚ)

def reaches : Formula Unit := .and (Interval.between x y) (.eq p (.rat m))

def peakCheck := Interval.solve D p m x y && decideSat [()] (reaches p x y m)

theorem peakCheck_iff : peakCheck D p x y m = true ↔
    (∀ t ∈ uIcc (x:ℝ) (y:ℝ), D.Holds (fun _ => t) ∧ p.eval (fun _ => t) ≤ m) ∧
    ∃ t ∈ uIcc (x:ℝ) (y:ℝ), p.eval (fun _ => t) = m := by
  rw [peakCheck,Bool.and_eq_true,← intervalSpectrum_check,Formula.check_iff,
    decideSat_iff [()] _ (by simp)]
  refine and_congr (intervalSpectrum_all D p x y m) ?_
  simp only [Formula.Sat,reaches,Formula.Holds,Interval.between_iff,Expr.eval]
  constructor
  · rintro ⟨z,hz,eq⟩
    refine ⟨z (),hz,?_⟩
    rwa [show (fun _ : Unit => z ()) = z by funext i; cases i; rfl]
  rintro ⟨t,ht,eq⟩
  exact ⟨fun _ => t,ht,eq⟩

theorem peak_iff (cert : peakCheck D p x y m = true) (a : ℝ) :
    a ∈ ray (intervalSpectrum D p x y) ↔ (m:ℝ) ≤ a := by
  obtain ⟨all,t,ht,e⟩ := (peakCheck_iff D p x y m).mp cert
  rw [intervalSpectrum_all]
  exact ⟨fun h => e ▸ (h t ht).2, fun ge u hu => ⟨(all u hu).1,(all u hu).2.trans ge⟩⟩

def peakSpectrum : Formula Unit :=
  if peakCheck D p x y m then .le (.rat m) (.var ()) else intervalSpectrum D p x y

theorem peakSpectrum_iff (a : ℝ) :
    a ∈ ray (peakSpectrum D p x y m) ↔
      JoinedIn (below D (.poly p) a) (realPoint (fun _ => x)) (realPoint (fun _ => y)) := by
  rw [← intervalSpectrum_iff,peakSpectrum]
  split
  · next h => exact (peak_iff D p x y m h a).symm
  rfl

theorem peakSpectrum_eq :
    ray (peakSpectrum D p x y m) =
      ray (spectrum [()] D (.poly p) (fun _ => x) (fun _ => y)) := by
  ext a
  rw [peakSpectrum_iff,spectrum_iff _ _ _ _ _ (by simp)]

def peakCheckM := (Interval.solveM D p m x y).and
  ((unitOp (reaches p x y m)).next (decideSatM [()]))

def peakCheckCost := Interval.cost D p m x y + (1 + work [()] (reaches p x y m) + 1) + 1

@[simp] theorem peakCheckM_out : (peakCheckM D p x y m).out = peakCheck D p x y m := by
  simp only [peakCheckM,peakCheck,Meter.and,Meter.both,Meter.next,unitOp,
    Interval.solveM_out,decideSatM_out]

theorem peakCheckM_steps : (peakCheckM D p x y m).steps = peakCheckCost D p x y m := by
  simp only [peakCheckM,peakCheckCost,Meter.and,Meter.both,Meter.next,unitOp,
    Interval.solveM_steps,decideSatM_steps]

def peakSpectrumM := (peakCheckM D p x y m).next fun ok =>
  if ok then unitOp (.le (.rat m) (.var ())) else intervalSpectrumM D p x y

def peakSpectrumCost := peakCheckCost D p x y m +
  (if peakCheck D p x y m then 1 else intervalSpectrumCost D p x y) + 1

@[simp] theorem peakSpectrumM_out :
    (peakSpectrumM D p x y m).out = peakSpectrum D p x y m := by
  simp only [peakSpectrumM,Meter.next,peakCheckM_out,peakSpectrum]
  split
  · rfl
  exact intervalSpectrumM_out _ _ _ _

theorem peakSpectrumM_steps :
    (peakSpectrumM D p x y m).steps = peakSpectrumCost D p x y m := by
  simp only [peakSpectrumM,Meter.next,peakCheckM_out,peakCheckM_steps,peakSpectrumCost]
  split <;> simp only [unitOp,intervalSpectrumM_steps]

assert_kernel_only peakCheck_iff
assert_kernel_only peak_iff
assert_kernel_only peakSpectrum_iff
assert_kernel_only peakSpectrum_eq
assert_kernel_only peakSpectrumM_out
assert_kernel_only peakSpectrumM_steps

end TetraStereo.Combinatorics.Universal.Cell
