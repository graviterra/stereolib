import TetraStereo.Gaussian.ScalarRealLaw
import TetraStereo.Gaussian.ScalarColumnAtom
import TetraStereo.Gaussian.ScalarColumnDistance

/-!
# Graviterra — when one integer degree suffices

A single integer atom has only one possible real law. Specializing
to degree one recognizes the graphs in the observed diagram. The
distance to that diagram is an integral over real degrees.
-/

noncomputable section
namespace Graviterra.ScalarIteration.History

open Set Function Hat ScalarTerms ScalarTable MeasureTheory RealDegree ScalarChain

theorem rigid {f : ℝ → ℝ} (h : RealDegree.Profile f) (d : ℕ)
    (s : ∀ n : ℕ, f ((n:ℝ)+1) = (DegreeLaw.atom d).transform n) (q : ℝ) :
    f q = max (q-((d:ℝ)+1)) 0 := by
  have z := s d
  rw [DegreeLaw.point_transform,sub_self,max_self] at z
  rcases le_total q ((d:ℝ)+1) with e|e
  · rw [max_eq_right (sub_nonpos.mpr e)]
    have b : min q 1 ≤ 1 := min_le_right _ _
    exact le_antisymm ((h.mono e).trans_eq z)
      ((h.vanish _ b).symm.trans_le (h.mono (min_le_left _ _)))
  rw [max_eq_left (sub_nonneg.mpr e)]
  obtain ⟨n,hn⟩ := exists_nat_gt q
  have a := h.bound _ _ e
  have b := h.bound q ((n:ℝ)+1) (by linarith only [hn])
  rw [s,DegreeLaw.point_transform,max_eq_left (by linarith only [e,hn] : 0 ≤ (n:ℝ)-d)] at b
  linarith only [z,a,b]

variable {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S}
  [Module ℚ (Space S)] (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (l : WithLinear D ℚ) (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X)
include hd cl l hx keep

theorem point (d : ℕ) :
    distribution hd cl l hx keep = DegreeLaw.atom d ↔
      law D X hd cl keep = Measure.dirac ((d:ℝ)+1) := by
  have s := sample hd cl hx keep l
  have h := real_law hd cl keep
  constructor
  · intro e
    rw [e] at s
    apply h.unique
    refine ⟨?_,?_,?_⟩
    · have a : ¬ (d:ℝ)+1 < 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
      simp [a]
    · simp
    intro q
    rw [integral_dirac]
    exact rigid (profile hd cl keep) d s q
  intro e
  rw [e] at h
  apply DegreeLaw.injective
  funext n
  rw [← s,DegreeLaw.point_transform,h.formula,integral_dirac,add_sub_add_right_eq_sub]

theorem graph_iff : D.has (ScalarTerms.graph X) ↔ law D X hd cl keep = Measure.dirac 1 := by
  rw [named_iff_atom hd cl l hx keep,point hd cl l hx keep,Nat.cast_zero,zero_add]

theorem distance :
    IsLeast {a : ℝ | ∃ P : Set (Bool → Space S), D.has P ∧
      ScalarTable.dist (ranked S) P (ScalarTerms.graph X) = a}
      (1 - ∫ d, max (2-d) 0 ∂law D X hd cl keep) := by
  have h := nearest hd cl l hx keep
  rw [DegreeLaw.mass_zero,← sample hd cl hx keep l,Nat.cast_one,one_add_one_eq_two,
    (real_law hd cl keep).formula] at h
  exact h

#print axioms rigid
#print axioms point
#print axioms graph_iff
#print axioms distance

end Graviterra.ScalarIteration.History
end
