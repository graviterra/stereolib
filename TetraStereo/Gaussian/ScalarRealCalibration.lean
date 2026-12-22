import TetraStereo.Gaussian.ScalarRealWidth
import TetraStereo.Gaussian.ScalarColumnError

/-!
# Graviterra — first positive defect and projected error at a real length

At any q ≥ 1 the optimal experiment vanishes exactly when q times
the quotient prediction rate is at most one. Away from this region
the same experiment gives an affine bound for arbitrary readouts.
-/

noncomputable section
namespace Graviterra.ScalarIteration.History

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D : Old (Space S)} {X U : Space S →+ Space S} {q : ℝ}

theorem split_length (h : 1 ≤ q) :
    ∃ (n : ℕ) (t : ℝ), t ∈ Icc (0:ℝ) 1 ∧ q = (n:ℝ)+1+t := by
  let n := ⌊q-1⌋₊
  have a : (n:ℝ) ≤ q-1 := Nat.floor_le (sub_nonneg.mpr h)
  have b : q-1 < (n:ℝ)+1 := Nat.lt_floor_add_one _
  exact ⟨n,q-((n:ℝ)+1),⟨by linarith only [a],by linarith only [b]⟩,by ring⟩

variable (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X)
include hd cl hx keep

theorem affine_bound (h : 1 ≤ q) : Bound D X q 1 (curve D X q) := by
  obtain ⟨n,t,ht,rfl⟩ := split_length h
  refine ⟨zero_le_one.trans h,le_rfl.trans zero_le_one,?_⟩
  intro J _ R Z p
  have a := predict_paths hd p.relation p.zero p.vertical hx keep ht n
  have b := a.trans (per_input hx ht hd cl keep (ScalarIteration.old p.relation _))
  rw [one_mul,add_comm (rank (start R) - rank Z)]
  exact sub_le_iff_le_add.mp b

variable [Module ℚ (Space S)] (l : WithLinear D ℚ) (hu : Admissible D U)
include l hu

theorem cutoff (q : ℝ) : curve D X q = 0 ↔ q * rate D X ≤ 1 := by
  rcases le_total q 1 with h|h
  · exact iff_of_true (vanish hd cl keep _ h)
      ((mul_le_of_le_one_left (rate_nonneg hd hx) h).trans (rate_bound hd hx))
  obtain ⟨n,t,ht,rfl⟩ := split_length h
  exact (threshold hx ht hd cl keep).symm.trans (calibrate hd cl l hu hx keep ht)

theorem observation_bound (h : 1 ≤ q) {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {P : Set (I → Space S)} (hp : D.has P) (i o : J → I) (k : K → I) :
    q * |score (ranked S) P i o k X - score (ranked S) P i o k U| ≤
      rank (select i '' P) + Fintype.card J * curve D X q := by
  simpa only [one_mul] using Bound.score_bound i o k hd cl l hu hx keep
    (affine_bound hd cl hx keep h) hp

#print axioms split_length
#print axioms affine_bound
#print axioms cutoff
#print axioms observation_bound

end Graviterra.ScalarIteration.History
end
