import TetraStereo.Gaussian.ShearFrames
import TetraStereo.Gaussian.ShearCuts
import TetraStereo.Gaussian.ShearLength
import TetraStereo.Gaussian.ShearTransport

/-!
# Graviterra — the literal weighted cuts on the original arithmetic function quotient

A specification can choose a different basis, real score and threshold on each
component at every depth. Both the shear and the map conjugating it to its cube
carry every such hat onto itself. Signed weighted readings are included via
Shear.weighted. There is no limiting boundary hypothesis in the theorem.
-/

noncomputable section
namespace Graviterra.Shear
open Function Filter Topology Hat

abbrev Cuts (I : Type) := (n : ℕ) → I → Adapted (depth n) (slots n)

variable {I : Type} (F : Cuts I) (J : Type)

def inputs (n : ℕ) : AddSubgroup (J → Alphabet I n) where
  carrier := {x | ∀ j i, x j i ∈ (F n i).upper}
  zero_mem' := fun _ _ => AddSubgroup.zero_mem _
  add_mem' := fun hx hy j i => (F _ i).upper.add_mem (hx j i) (hy j i)
  neg_mem' := fun hx j i => (F _ i).upper.neg_mem (hx j i)

abbrev Reports (n : ℕ) := J → (i : I) → (F n i).Record

def reports (n : ℕ) (x : J → Alphabet I n) : Reports F J n :=
  fun j i => (F n i).record (x j i)

variable [Fintype I] [Nonempty I] (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)

/-- Set J to Fin 1 for the unary score cut. Other arities give products. -/
def frameCut : Label (gaussian I u hu) J := inputs F J

variable [Fintype J]

theorem reports_tiny :
    Tendsto (fun n => size ((gaussian I u hu).V n) (Reports F J n))
      (along (gaussian I u hu)) (𝓝 0) :=
  (records_limit (E := Core) (J := J) (fun n => card_stage (depth n) (slots n))
    (fun n i => (F n i).score) (fun n i => (F n i).threshold)).mono_left hu

theorem fixed_frame_shear :
    tupleMap J (shear I u hu) '' hat (frameCut F J u hu) = hat (frameCut F J u hu) := by
  refine fixed_of_record (stageShear I u hu) (frameCut F J u hu) ?_
    (reports F J) (reports_tiny F J u hu) ?_
  · exact fun n => (repeatFrame_bij I _ (U_bij (depth n) (slots n))).1
  intro n x y hx hy e j i
  exact (F n i).shear_sub (hx j i) (hy j i) (congrFun (congrFun e j) i)

theorem fixed_frame_cuber :
    tupleMap J (cuber I u hu) '' hat (frameCut F J u hu) = hat (frameCut F J u hu) := by
  refine fixed_of_record (stageCube I u hu) (frameCut F J u hu) ?_
    (reports F J) (reports_tiny F J u hu) ?_
  · exact fun n => (repeatFrame_bij I _ (L_bij (depth n) (slots n))).1
  intro n x y hx hy e j i
  exact (F n i).cube_sub (hx j i) (hy j i) (congrFun (congrFun e j) i)

#print axioms reports_tiny
#print axioms fixed_frame_shear
#print axioms fixed_frame_cuber

end Graviterra.Shear
end
