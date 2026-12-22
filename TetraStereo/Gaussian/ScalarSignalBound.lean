import TetraStereo.Gaussian.ScalarSignalTrace
import TetraStereo.Gaussian.ScalarRealCalibration

/-!
# Graviterra — the readout dimension bounds the gain in any projected score

An observation can use many equations and then retain only a short
readout. For the positive deviation the profile term can be charged
to the smaller of these two lengths.
-/

noncomputable section
namespace Graviterra.ScalarIteration.Signal

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D : Old (Space S)} {X U : Space S →+ Space S}
  {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  (i o : J → I) (k : K → I)
  (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  [Module ℚ (Space S)] (l : WithLinear D ℚ) (hu : Admissible D U)
  (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X)
  {q : ℝ} (hq : 1 ≤ q) {P : Set (I → Space S)} (hp : D.has P)
include hd cl l hu hx keep hq hp

theorem rise :
    q * (score (ranked S) P i o k X - score (ranked S) P i o k U) ≤
      rank (select i '' P) + Fintype.card K * History.curve D X q := by
  obtain ⟨n,t,ht,rfl⟩ := History.split_length hq
  have a := estimate i o k hd cl l hu hp n
  have b := estimate i o k hd cl l hu hp (n+1)
  have e : rank (select prev '' trace i o k P (n+1)) ≤ rank (trace i o k P n) :=
    mono (ranks S) (image_has (select_has (ambient S).alg prev)
      (hd (observed i o k hp (n+1)))) (hd (observed i o k hp n)) (shorter i o k)
  have c := blend_le ht (e.trans a) b
  rw [blend,blend,Nat.cast_succ] at c
  have f := History.per_input hx ht hd cl keep (observed i o k hp (n+1))
  rw [profit,charge,blend] at f
  have g := mul_le_mul_of_nonneg_left (recorded i o k hd hp (n+1) hx keep) (zero_le_one.trans hq)
  linarith only [c,f,g]

theorem smaller :
    q * (score (ranked S) P i o k X - score (ranked S) P i o k U) ≤
      rank (select i '' P) + (min (Fintype.card J) (Fintype.card K) : ℕ) * History.curve D X q := by
  rcases le_total (Fintype.card J) (Fintype.card K) with h|h
  · rw [min_eq_left h]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (zero_le_one.trans hq)).trans
      (History.observation_bound hd cl hx keep l hu hq hp i o k)
  rw [min_eq_right h]
  exact rise i o k hd cl l hu hx keep hq hp

#print axioms rise
#print axioms smaller

end Graviterra.ScalarIteration.Signal
end
