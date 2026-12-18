import TetraStereo.Combinatorics.UniversalMolClarParitySignal

/-! # Equivalence of the raw and physical singleton conditions -/
namespace TetraStereo.Clar.Matching
open Finset Frame Comparison Parity Metric Filter MeasureTheory
open scoped Classical Topology ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop}

theorem basis_power (c : Chart E) (a : Coeff E) : (powerRead E).read a = ‖basis c a‖ ^ 2 := by
  change energy ((basis c a).val : Bits I → ℂ) = ‖(basis c a).val‖ ^ 2
  simp only [energy,Complex.normSq_eq_norm_sq,EuclideanSpace.norm_sq_eq]

theorem coords_unit (c : Chart E) (x : UnitState E) :
    (powerRead E).read (coordinates c x.val) = 1 := by
  change energy (signal E _) = 1
  rw [evaluate,unit x]

theorem state_of_one (c : Chart E) (a : Coeff E) (e : (powerRead E).read a = 1) :
    ∃ x : UnitState E, amp x = signal E a := by
  rw [basis_power c] at e
  exact ⟨⟨basis c a,mem_sphere_zero_iff_norm.mpr (by nlinarith [norm_nonneg (basis c a)])⟩,rfl⟩

def UniqueState (A : Finset (Bits I)) (x : UnitState E) :=
  ∀ y : UnitState E, Observed A x y → Aligned (amp x) (amp y)

theorem determined_iff (c : Chart E) (A : Finset (Bits I)) (x : UnitState E) :
    Determined (powerRead E) (panelRead E A) (coordinates c x.val) ↔ UniqueState A x := by
  have ex : signal E (coordinates c x.val) = amp x := evaluate c _
  constructor
  · intro h y v
    have ey : signal E (coordinates c y.val) = amp y := evaluate c _
    have e : ∀ z : A, (panelRead E A z).read (coordinates c y.val) =
        (panelRead E A z).read (coordinates c x.val) := by
      intro z
      simp only [panelRead,intensity,ey,ex]
      exact (v z.val z.property).symm
    have p := aligned_signal (h _ ((coords_unit c y).trans (coords_unit c x).symm) e)
    rwa [ex,ey] at p
  intro h b u v
  obtain ⟨y,ey⟩ := state_of_one c b (u.trans (coords_unit c x))
  apply aligned_back c
  rw [ex,←ey]
  apply h y
  intro z p
  rw [ey,←ex]
  exact (v ⟨z,p⟩).symm

assert_kernel_only determined_iff
end
end TetraStereo.Clar.Matching
