import TetraStereo.Gaussian.ScalarRealCalibration
import TetraStereo.Gaussian.ScalarColumnMixture

/-!
# Graviterra — attaining both positive parts at a real length

For a mixture of two visible actions and an avoiding reference, take
the sum of the old trajectories for the active visible components.
The resulting lower bound already uses the real length.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain History

variable {S : Hat.System} {D : Old (Space S)} {A B U X : Space S →+ Space S}
  {a b q t : ℝ} {n : ℕ}

theorem charge_bound {J : Type} [Fintype J] {P : Set (Index (n+1) J → Space S)}
    (hp : (ambient S).alg.has P) (ht : t ∈ Icc (0:ℝ) 1) : charge t P ≤ rank P := by
  have eq : rank P = rank (select prev '' P) + rank (fibre P) :=
    nullity (ranks S) (select_has (ambient S).alg prev) hp
  rw [charge_eq t hp,eq]
  exact add_le_add le_rfl (mul_le_of_le_one_left (nonneg (ranks S) (fibre_has hp)) ht.2)

variable [Module ℚ (Space S)] (hd : InAmbient (ambient S) D)
  (cl : ScalarGenerated.Closed (ambient S) D)
  (l : WithLinear D ℚ) (mix : Mixture D A B U X a b) (keep : Preserves D X)

include hd cl l mix keep

theorem Mixture.real_lower (hq' : 1 ≤ q) :
    max (q*a-1) 0 + max (q*b-1) 0 ≤ curve D X q := by
  obtain ⟨n,t,ht,eq⟩ := split_length hq'
  let F : Set (Index (n+1) Unit → Space S) := univ
  let P := list A F
  let Q := list B F
  have hp : D.has P := list_old mix.first D.full
  have hq : D.has Q := list_old mix.second D.full
  have hP : rank P = 1 := rank_full (hd mix.first) (n+1)
  have hQ : rank Q = 1 := rank_full (hd mix.second) (n+1)
  have lo {R : Set (Index (n+1) Unit → Space S)} (hr : D.has R) :
      q*(a * rank (list A R) + b * rank (list B R)) - rank R ≤ curve D X q := by
    rw [eq]
    apply le_trans _ (test_le hd cl mix.evaluated keep ht hr)
    rw [profit,mix.reads hr]
    apply sub_le_sub _ (charge_bound (hd hr) ht)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg mix.rest (nonneg (ranks S) (labeled mix.generic.graph (hd hr))))) (zero_le_one.trans (eq ▸ hq'))
  have left := lo hp
  have right := lo hq
  rw [hP,full_contact hd mix.first (show list A univ ⊆ P from Subset.rfl)] at left
  rw [hQ,full_contact hd mix.second (show list B univ ⊆ Q from Subset.rfl)] at right
  have pp : 0 ≤ q := zero_le_one.trans hq'
  have lb : 0 ≤ q*(b*rank (list B P)) :=
    mul_nonneg pp (mul_nonneg mix.b_pos (nonneg (ranks S) (labeled (hd mix.second) (hd hp))))
  have ra : 0 ≤ q*(a*rank (list A Q)) :=
    mul_nonneg pp (mul_nonneg mix.a_pos (nonneg (ranks S) (labeled (hd mix.first) (hd hq))))
  have p : P ⊆ plus P Q := fun x h => ⟨_,h,0,(ambient S).zero (hd hq),add_zero _⟩
  have subQ : Q ⊆ plus P Q := fun x h => ⟨0,(ambient S).zero (hd hp),_,h,zero_add _⟩
  have both := lo (ScalarMatrixRules.sum l hp hq)
  rw [full_contact hd mix.first p,full_contact hd mix.second subQ] at both
  have cap : rank (plus P Q) + rank (P ∩ Q) = rank P + rank Q := modular (ranks S) (hd hp) (hd hq)
  have pos : 0 ≤ rank (P ∩ Q) := nonneg (ranks S) (hd (D.cap hp hq))
  rcases le_total 0 (q*a-1) with ha|ha <;>
    rcases le_total 0 (q*b-1) with hb|hb
  · rw [max_eq_left ha,max_eq_left hb]; linarith only [cap,pos,hP,hQ,both]
  · rw [max_eq_left ha,max_eq_right hb]; linarith only [left,lb]
  · rw [max_eq_right ha,max_eq_left hb]; linarith only [right,ra]
  rw [max_eq_right ha,max_eq_right hb,add_zero]
  exact curve_nonneg hd cl keep q

#print axioms charge_bound
#print axioms Mixture.real_lower

end Graviterra.ScalarIteration
end
