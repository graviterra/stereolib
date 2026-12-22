import TetraStereo.Gaussian.ScalarBinaryLift
import TetraStereo.Gaussian.ScalarExterior
import TetraStereo.Gaussian.ScalarAlignFamily

/-!
# Graviterra — the weighted binary frame family in the regular presentation

An input is a binary basis and one signed weight vector with its
threshold. Component h reads the basis h⁻¹g. The recipe uses only
lifts of the eight binary coordinates. It never asks lifts to form a
representation over the higher residue rings.
-/

noncomputable section
namespace Graviterra.Gaussian.Physical

open Shear Hat ScalarTerms ScalarTable Fold Align

abbrev G := Binary.Sym
abbrev Input := G × Shear.Test
def base (n : ℕ) (g : G) : Frame (depth n) := raised n (Binary.mat_inv g)
def readings : Family Input where
  basis a n := inOrder (base n a.1) occupancy
  test a _ := normalized a.2
def request (a : Input) (h : G) : Input := (h⁻¹*a.1,a.2)
def rotation : Frames G := fun n h => base n h⁻¹

theorem reduced (n : ℕ) (g : G) : (base n g).parity = Binary.mat g⁻¹ :=
  reducing n (Binary.mat_inv g)

theorem ordered (n : ℕ) (g : G) :
    (inOrder (base n g) occupancy).parity =
      (Frame.reduce n).mapMatrix (perm (depth n) occupancy) * Binary.mat g⁻¹ := by
  rw [← reduced n g]
  exact map_mul ((Frame.reduce n).mapMatrix (m := Site)) (perm (depth n) occupancy) (base n g).dual

theorem aligned : readings.Aligned request rotation := by
  refine ⟨fun _ _ _ => rfl,?_⟩
  rintro ⟨g,t⟩ n h
  change (inOrder (base n (h⁻¹*g)) occupancy).parity =
    (combine (base n h⁻¹) (inOrder (base n g) occupancy)).parity
  rw [combined,ordered,ordered,reduced,mul_inv_rev,Binary.mat_mul,mul_assoc]

def cuts (a : Input) := tested (readings.bases G (request a)) (readings.weights G (request a))
theorem original (g : G) (p : Shear.Test) (n : ℕ) (h : G) (x : Core n) :
    x ∈ (cuts (g,p) n h).upper ↔
    ∀ w : Word (slots n),
      (∑ j, triple p.1 p.2.1 p.2.2.1 (occupancy (w j))) / Real.sqrt (slots n) < p.2.2.2 →
        (base n (h⁻¹*g)).coords (slots n) x w = 0 :=
  physical_mem n (base n (h⁻¹*g)) p x

variable (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)

def sensor (g : G) (p : Shear.Test) := un (frameCut (cuts (g,p)) Unit u hu)

theorem equivariant (k g : G) (p : Shear.Test) :
    left u hu k '' sensor u hu g p = sensor u hu (k*g) p := by
  exact covariance u hu (fun n b => inOrder (base n b) occupancy)
    (fun _ _ => normalized p) k g

variable [Module ℚ (V G u hu)]

def covariant := (readings.coordinated u hu request).completed
def separate := readings.many G u hu
def common := (readings.together G u hu).completed

theorem has_sensor (a : Input) :
    (covariant u hu).has (hat (frameCut (cuts a) Unit u hu)) :=
  (readings.coordinated u hu request).seen _ ⟨a,rfl⟩

theorem cov : Selection (covariant u hu) := readings.selected_coords u hu request
theorem sep : Selection (separate u hu) := readings.selected_many G u hu
theorem com : Selection (common u hu) := readings.selected_together G u hu

theorem exact_profile (c : Dyadic.Field2) :
    profile (covariant u hu) c = profile (separate u hu) c ∧
    profile (covariant u hu) c = profile (common u hu) c :=
  ⟨aligned.rigidity u hu c,aligned.profiles u hu c⟩

theorem same_bad :
    excluded (covariant u hu) = excluded (separate u hu) ∧
    excluded (covariant u hu) = excluded (common u hu) :=
  ⟨Set.ext fun c => same_exclusion (cov u hu) (sep u hu) (exact_profile u hu c).1,
    Set.ext fun c => same_exclusion (cov u hu) (com u hu) (exact_profile u hu c).2⟩

theorem same_named (c : Dyadic.Field2) :
    ((covariant u hu).has (ScalarTerms.graph (action G u hu c)) ↔
      (separate u hu).has (ScalarTerms.graph (action G u hu c))) ∧
    ((covariant u hu).has (ScalarTerms.graph (action G u hu c)) ↔
      (common u hu).has (ScalarTerms.graph (action G u hu c))) :=
  ⟨same_graph (cov u hu) (sep u hu) (exact_profile u hu c).1,
    same_graph (cov u hu) (com u hu) (exact_profile u hu c).2⟩

#print axioms aligned
#print axioms original
#print axioms equivariant
#print axioms has_sensor
#print axioms exact_profile
#print axioms same_bad
#print axioms same_named

end Graviterra.Gaussian.Physical
end
