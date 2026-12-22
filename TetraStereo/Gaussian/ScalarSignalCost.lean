import TetraStereo.Gaussian.ScalarSignalHull

/-!
# Graviterra — the excess cost of the recorded histories

The old hull has rank between m times the reference score and that
quantity plus the original input rank. The optimal additive constant
depends only on the responses under preserving assignments.
-/

noncomputable section
namespace Graviterra.ScalarIteration.Signal

open Set Function Hat ScalarTerms ScalarTable ScalarChain

variable {S : Hat.System} {D : Old (Space S)} {U X : Space S →+ Space S}
  {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {F G : Readout S K} {P : Set (I → Space S)}

def overhead (D : Old (Space S)) (U : Space S →+ Space S) (F : Readout S K) : ℝ :=
  ⨆ n : ℕ, width D F n - ((n:ℝ)+1) * rank (F U)

def Presents (D : Old (Space S)) (F : Readout S K) : Prop :=
  ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (P : Set (I → Space S))
    (i o : J → I) (k : K → I), D.has P ∧ F = response P i o k

omit [Fintype K] in
theorem overhead_eq (h : ∀ T : Space S →+ Space S, Preserves D T → F T = G T)
    (keep : Preserves D U) : overhead D U F = overhead D U G := by
  simp only [overhead,width,identical h,h U keep]

omit [Fintype K] in
theorem overhead_le {a : ℝ} (h : ∀ n : ℕ, width D F n ≤ a + ((n:ℝ)+1) * rank (F U)) :
    overhead D U F ≤ a := ciSup_le fun n => sub_le_iff_le_add.mpr (h n)

variable (i o : J → I) (k : K → I) (hd : InAmbient (ambient S) D)
  (cl : ScalarGenerated.Closed (ambient S) D) (hp : D.has P)
include hd cl

include hp in
theorem hull_trace (n : ℕ) :
    width D (response P i o k) n ≤ rank (trace i o k P n) :=
  mono (ranks S) (hd (named hd cl _ _)) (hd (observed i o k hp n))
    (least_hull (observed i o k hp n) fun _ p _ h => mark i o k hp p h n)

theorem recorded_hull (hf : Presents D F)
    (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X) (n : ℕ) :
    rank (F X) ≤ rank (list X (hull D F n)) := by
  obtain ⟨I,J,_,_,P,i,o,k,p,rfl⟩ := hf
  exact History.rank_supported hx (image_has (select_has (ambient S).alg k)
    (part_has (graph_residual i o hx) (hd p))) (hd (named hd cl _ _))
    fun _ h => realized keep h

variable [Module ℚ (Space S)] (l : WithLinear D ℚ) (hu : Admissible D U)
include l hu

include hp in
theorem original_charge :
    overhead D U (response P i o k) ≤ rank (select i '' P) :=
  overhead_le fun n => (hull_trace i o k hd cl hp n).trans (estimate i o k hd cl l hu hp n)

variable (hf : Presents D F)
include hf

theorem spending (n : ℕ) :
    width D F n ≤ overhead D U F + ((n:ℝ)+1)*rank (F U) := by
  apply sub_le_iff_le_add.mp
  refine le_ciSup (f := fun m : ℕ => width D F m - ((m:ℝ)+1)*rank (F U)) ?_ n
  obtain ⟨I,J,_,_,P,i,o,k,p,rfl⟩ := hf
  refine ⟨rank (select i '' P),?_⟩
  rintro _ ⟨m,rfl⟩
  exact sub_le_iff_le_add.mpr
    ((hull_trace i o k hd cl p m).trans (estimate i o k hd cl l hu p m))

theorem unavoidable (n : ℕ) :
    ((n:ℝ)+1)*rank (F U) ≤ width D F n :=
  (mul_le_mul_of_nonneg_left (recorded_hull hd cl hf hu.graph hu.keep n)
    (by positivity : 0 ≤ (n:ℝ)+1)).trans
    ((all_iff hd cl l hu.graph hu.keep).mpr hu.avoids n (named hd cl F n))

theorem nonnegative : 0 ≤ overhead D U F :=
  le_of_add_le_add_right (by rw [zero_add]; exact
    (unavoidable hd cl l hu hf 0).trans (spending hd cl l hu hf 0))

#print axioms overhead_eq
#print axioms original_charge
#print axioms spending
#print axioms unavoidable
#print axioms nonnegative

end Graviterra.ScalarIteration.Signal
end
