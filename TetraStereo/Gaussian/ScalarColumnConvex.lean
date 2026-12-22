import TetraStereo.Gaussian.ScalarColumnPotential

/-!
# Graviterra — convexity from two overlapping windows

Dropping the last entry saves the rank of its fibre. Adding a new
entry to a translated copy costs at most the same rank. The change
in the column reward has opposite signs in the two comparisons.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable
variable {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S}
  {J : Type} [Fintype J] {n : ℕ}

theorem before (hx : (ambient S).alg.has (ScalarTerms.graph X))
    {P : Set (Index (n+1) J → Space S)} (hp : (ambient S).alg.has P) :
    gain X P - gain X (select prev '' P) ≤ rank (list X P) - rank (fibre P) := by
  have eq : rank P = rank (select prev '' P) + rank (fibre P) :=
    nullity (ranks S) (select_has (ambient S).alg prev) hp
  have a := mul_le_mul_of_nonneg_left (prefix_rank hx hp)
    (show 0 ≤ (n:ℝ)+1 by positivity)
  rw [gain,gain,Nat.cast_succ,add_mul,one_mul]
  linarith only [a,eq]

theorem after (hd : InAmbient (ambient S) D) (hx : (ambient S).alg.has (ScalarTerms.graph X))
    (keep : Preserves D X) {P : Set (Index n J → Space S)} (hp : D.has P) :
    rank (list X P) - rank (fibre P) ≤ gain X (window P) - gain X P := by
  have a := mul_le_mul_of_nonneg_left (more_lists hd hx hp keep)
    (show 0 ≤ (n:ℝ)+1+1 by positivity)
  rw [gain,gain,Nat.cast_succ]
  linarith only [a,window_budget (hd hp),smaller_fibre (hd hp)]

def slope (D : Old (Space S)) (X : Space S →+ Space S) (n : ℕ) :=
  potential D X (n+1) - potential D X n

variable [Module ℚ (Space S)] (hd : InAmbient (ambient S) D)
  (cl : ScalarGenerated.Closed (ambient S) D) (l : WithLinear D ℚ)
  (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X)
include hd cl l hx

theorem upper_slope {P : Set (Index (n+1) Unit → Space S)}
    (hp : D.has P) (e : gain X P = potential D X (n+1)) :
    slope D X n ≤ rank (list X P) - rank (fibre P) := by
  have h := le_potential hd cl l hx (ScalarMatrixRules.map_image (select_has D prev) hp)
  rw [slope,← e]
  exact (sub_le_sub_left h _).trans (before hx (hd hp))

theorem slope_bound (n : ℕ) : slope D X n ≤ 1 := by
  obtain ⟨_,hp,e,_⟩ := maximizer hd cl l hx (n+1)
  exact (upper_slope hd cl l hx hp e).trans ((sub_le_self _
    (nonneg (ranks S) (fibre_has (hd hp)))).trans (unit_size hx (hd hp)))

include keep
theorem lower_slope {P : Set (Index n Unit → Space S)}
    (hp : D.has P) (e : gain X P = potential D X n) :
    rank (list X P) - rank (fibre P) ≤ slope D X n := by
  rw [slope,← e]
  exact (after hd hx keep hp).trans (sub_le_sub (le_potential hd cl l hx (old_window hp)) le_rfl)

theorem convex : Monotone (slope D X) := by
  apply monotone_nat_of_le_succ
  intro n
  obtain ⟨_,hp,e,_⟩ := maximizer hd cl l hx (n+1)
  exact (upper_slope hd cl l hx hp e).trans (lower_slope hd cl l hx keep hp e)

theorem slope_nonneg (n : ℕ) : 0 ≤ slope D X n := by
  refine le_trans ?_ (convex hd cl l hx keep (Nat.zero_le n))
  rw [slope,potential_zero hd cl l hx,sub_zero]
  exact potential_nonneg hd cl l hx _

theorem increasing : Monotone (potential D X) :=
  monotone_nat_of_le_succ fun n => sub_nonneg.mp (slope_nonneg hd cl l hx keep n)

#print axioms before
#print axioms after
#print axioms slope_bound
#print axioms convex
#print axioms slope_nonneg
#print axioms increasing

end Graviterra.ScalarIteration
end
