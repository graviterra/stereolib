import TetraStereo.Gaussian.ScalarRealLower

/-!
# Graviterra — the exact real curve for two visible alternatives

For lengths between one and two only the larger share can pay for a
whole input. At greater lengths both trajectories fit in the budget.
Each share contributes its own positive part.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain History
variable {S : Hat.System} {D : Old (Space S)} {A B U X : Space S →+ Space S}
  {a b q t : ℝ} {n : ℕ}

theorem small_share {x y z r : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (rest : 0 ≤ 1-a-b)
    (ha : x-z ∈ Icc (0:ℝ) 1) (hb : y-z ∈ Icc (0:ℝ) 1)
    (le : y ≤ x) (h : x + t*y ≤ r) :
    (1+t)*(a*x + b*y + (1-a-b)*z) - r ≤ max ((1+t)*a-1) 0 := by
  have c : x-y ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr le,by linarith only [ha.2,hb.1]⟩
  have p := mul_nonneg (add_nonneg zero_le_one ht.1) (mul_nonneg rest hb.1)
  exact le_trans (by linarith only [h,p] :
    (1+t)*(a*x+b*y+(1-a-b)*z)-r ≤ ((1+t)*a-1)*(x-y)) (product_cap c)

variable [Module ℚ (Space S)] (hd : InAmbient (ambient S) D)
  (cl : ScalarGenerated.Closed (ambient S) D) (l : WithLinear D ℚ)
  (mix : Mixture D A B U X a b)
  (ht : t ∈ Icc (0:ℝ) 1)
include hd cl l mix ht

theorem Mixture.short {P : Set (Index 1 Unit → Space S)} (hp : D.has P) :
    profit X t P ≤ max ((1+t)*a-1) 0 + max ((1+t)*b-1) 0 := by
  have ha := unit_increment hd cl l mix.generic (hd mix.first) mix.keepsA hp
  have hb := unit_increment hd cl l mix.generic (hd mix.second) mix.keepsB hp
  have c := pair_base (hd mix.first) (hd mix.second) mix.apart (hd hp)
  have h := hd (ScalarMatrixRules.map_image (select_has D prev) hp)
  have bound {F : Space S →+ Space S} (g : D.has (ScalarTerms.graph F)) :
      rank (list F P) ≤ rank (select prev '' P) :=
    (prefix_rank (n := 0) (hd g) (hd hp)).trans
      (mono (ranks S) (labeled (hd g) h) h (fun _ h => h.1))
  rw [profit,mix.reads hp,Nat.cast_zero,zero_add]
  rcases le_total (rank (list B P)) (rank (list A P)) with e|e
  · refine le_trans ?_ (le_add_of_nonneg_right (le_max_right _ _))
    apply small_share ht mix.rest ha hb e
    rw [charge]
    refine le_trans ?_ (blend_le ht (bound mix.first) c)
    rw [blend]
    exact le_of_eq (by ring)
  refine le_trans ?_ (le_add_of_nonneg_left (le_max_right _ _))
  rw [add_comm (a*_),show 1-a-b = 1-b-a by ring]
  apply small_share ht (by linarith only [mix.rest]) hb ha e
  rw [charge]
  refine le_trans ?_ (blend_le ht (bound mix.second) c)
  rw [blend]
  exact le_of_eq (by ring)

theorem Mixture.long {P : Set (Index (n+2) Unit → Space S)} (hp : D.has P) :
    profit X t P ≤ max (((n:ℝ)+2+t)*a-1) 0 + max (((n:ℝ)+2+t)*b-1) 0 := by
  have ha := unit_increment hd cl l mix.generic (hd mix.first) mix.keepsA hp
  have hb := unit_increment hd cl l mix.generic (hd mix.second) mix.keepsB hp
  have prior := pair_budget (hd mix.first) (hd mix.second) mix.apart hd cl mix.generic n
    (ScalarMatrixRules.map_image (select_has D prev) hp)
  have now := pair_budget (hd mix.first) (hd mix.second) mix.apart hd cl mix.generic (n+1) hp
  have low := (add_le_add (add_le_add
    (prefix_rank (hd mix.first) (hd hp)) (prefix_rank (hd mix.second) (hd hp)))
    (mul_le_mul_of_nonneg_left (prefix_rank mix.generic.graph (hd hp))
      (Nat.cast_nonneg (α := ℝ) n))).trans prior
  rw [Nat.cast_succ] at now
  have g := blend_le ht low now
  apply le_trans _ (add_le_add (product_cap ha) (product_cap hb))
  rw [profit,charge,mix.reads hp,Nat.cast_succ]
  unfold blend at g ⊢
  linarith only [g]

variable (keep : Preserves D X)
omit ht in
include keep in
theorem Mixture.real_formula (hq : 1 ≤ q) :
    curve D X q = max (q*a-1) 0 + max (q*b-1) 0 := by
  refine le_antisymm ?_ (mix.real_lower hd cl l keep hq)
  obtain ⟨n,t,ht,rfl⟩ := split_length hq
  apply (upper_iff hd cl mix.evaluated keep ht).mpr
  intro P hp
  cases n with
  | zero =>
    rw [Nat.cast_zero,zero_add]
    exact mix.short hd cl l ht hp
  | succ n =>
    rw [Nat.cast_succ,show (n:ℝ)+1+1 = (n:ℝ)+2 by ring]
    exact mix.long hd cl l ht hp

#print axioms small_share
#print axioms Mixture.short
#print axioms Mixture.long
#print axioms Mixture.real_formula

end Graviterra.ScalarIteration
end
