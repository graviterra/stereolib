import TetraStereo.Gaussian.ScalarRealEnvelope
import TetraStereo.Gaussian.RealDegree

/-!
# Graviterra — the real degree law of an operator

The measure on [1,∞) is read off from optimal old observations.
Missing mass is assigned to infinity. The positive-part transform at
integer lengths equals the original maximum column defect.
-/

noncomputable section
namespace Graviterra.ScalarIteration.History

open Set Function Hat ScalarTerms ScalarTable MeasureTheory RealDegree

variable {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S}
  {n : ℕ} {J : Type} [Fintype J]
  (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X)

omit [Fintype J] in
theorem profit_one (P : Set (Index (n+1) J → Space S)) :
    profit X 1 P = gain X P := by
  simp [profit,charge,blend,gain]

include hd cl keep

theorem profile : RealDegree.Profile (curve D X) :=
  ⟨curve_convex hd cl keep,monotone hd cl keep,lip hd cl keep,vanish hd cl keep⟩

theorem exists_unique : ∃! μ : Measure ℝ, Represents μ (curve D X) :=
  (profile hd cl keep).representation

def law (D : Old (Space S)) (X : Space S →+ Space S)
    (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
    (keep : Preserves D X) : Measure ℝ :=
  (profile hd cl keep).cdf.measure

theorem real_law : Represents (law D X hd cl keep) (curve D X) :=
  (profile hd cl keep).represents

theorem cumulative (x : ℝ) : (law D X hd cl keep).real (Iic x) = right (curve D X) x :=
  (real_law hd cl keep).cumulative x

variable [Module ℚ (Space S)] (l : WithLinear D ℚ)
include l hx

theorem integer (n : ℕ) : curve D X ((n:ℝ)+1) = potential D X n := by
  cases n with
  | zero =>
    rw [potential_zero hd cl l hx]
    exact vanish hd cl keep _ (by norm_num)
  | succ n =>
    have h : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
    rw [Nat.cast_succ]
    apply le_antisymm
    · apply (upper_iff hd cl hx keep h).mpr
      intro P hp
      rw [profit_one]
      exact le_potential hd cl l hx hp
    obtain ⟨P,hp,e,_⟩ := maximizer hd cl l hx (n+1)
    rw [← e,← profit_one]
    exact test_le hd cl hx keep h hp

theorem sample (n : ℕ) :
    curve D X ((n:ℝ)+1) = (distribution hd cl l hx keep).transform n := by
  rw [representation hd cl l hx keep,integer hd cl hx keep l]

#print axioms profit_one
#print axioms profile
#print axioms exists_unique
#print axioms real_law
#print axioms cumulative
#print axioms integer
#print axioms sample

end Graviterra.ScalarIteration.History
end
