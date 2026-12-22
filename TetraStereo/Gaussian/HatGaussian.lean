import TetraStereo.Gaussian.HatMutual
import TetraStereo.Gaussian.ShearFrames

/-!
# Graviterra — the exact bicommutant for Gaussian arithmetic hats

The exterior stage with any nonempty finite set of frames is a power
of one cyclic group. The rational module structure is produced from the
verified integer defect estimates for the actual shear stages.
-/

noncomputable section
namespace Graviterra.Hat

open Filter Set

theorem stage_presented (N m : ℕ) : Presents (2^N) (Shear.Stage N m) := by
  induction m with
  | zero => exact Presents.cyclic (2^N)
  | succ m ih =>
    have pair := ih.prod ih
    have half := pair.prod pair
    exact half.prod half

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)

theorem gaussian_presented : Presented (Shear.gaussian I u hu) :=
  fun n => ⟨2^(Shear.depth n),(stage_presented (Shear.depth n) (Shear.slots n)).power I⟩

theorem gaussian_bicommutant :
    let S := Shear.gaussian I u hu
    letI := rational S (regular_int S (Shear.stageShear I u hu) (Shear.regular I u hu))
    (preservers S).centralizer = graphs S ∧
    (graphs S).centralizer = preservers S ∧
    (preservers S).centralizer.centralizer = preservers S ∧
    (graphs S).centralizer.centralizer = graphs S ∧
    (lifts S).centralizer.centralizer = graphs S := by
  let S := Shear.gaussian I u hu
  letI := rational S (regular_int S (Shear.stageShear I u hu) (Shear.regular I u hu))
  have h := gaussian_presented I u hu
  exact ⟨preservers_commutant S,graphs_commutant S h,bicommutant S h⟩

#print axioms stage_presented
#print axioms gaussian_presented
#print axioms gaussian_bicommutant

end Graviterra.Hat
