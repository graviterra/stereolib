import TetraStereo.Gaussian.ScalarSignalCost

/-!
# Graviterra — asymptotic rank of the output histories

Concavity forces the overhead estimates to increase to their least
upper bound. The reference score is the asymptotic marginal rank.
-/

noncomputable section
namespace Graviterra.ScalarIteration.Signal

open Set Function Filter Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D : Old (Space S)} {X U : Space S →+ Space S}
  {K : Type} [Fintype K] {F : Readout S K}
  (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  [Module ℚ (Space S)] (l : WithLinear D ℚ) (hu : Admissible D U)
  (hf : Presents D F)
include hd cl l hu hf

theorem marginal_lower (n : ℕ) : rank (F U) ≤ increment D F (n+1) := by
  by_contra! a
  obtain ⟨m,h⟩ := exists_nat_gt
    ((width D F n - (n:ℝ)*increment D F (n+1) - rank (F U)) /
      (rank (F U) - increment D F (n+1)))
  have b := (div_lt_iff₀ (sub_pos.mpr a)).mp h
  linarith only [unavoidable hd cl l hu hf m,supporting (F := F) hd cl n m,b]

theorem increasing :
    Monotone (fun n : ℕ => width D F n - ((n:ℝ)+1)*rank (F U)) := by
  refine monotone_nat_of_le_succ fun n => ?_
  simp only [add_one hd cl,Nat.cast_succ]
  linarith only [marginal_lower hd cl l hu hf n]

theorem asymptotic : Tendsto
    (fun n : ℕ => width D F n - ((n:ℝ)+1)*rank (F U)) atTop (nhds (overhead D U F)) := by
  apply tendsto_atTop_ciSup (increasing hd cl l hu hf)
  refine ⟨overhead D U F,?_⟩
  rintro _ ⟨n,rfl⟩
  exact sub_le_iff_le_add.mpr (spending hd cl l hu hf n)

theorem marginal_limit :
    Tendsto (fun n : ℕ => increment D F (n+1)) atTop (nhds (rank (F U))) := by
  let a := fun n : ℕ => width D F n - ((n:ℝ)+1)*rank (F U)
  have b : Tendsto a atTop (nhds (overhead D U F)) := asymptotic hd cl l hu hf
  have c := ((b.comp (tendsto_add_atTop_nat 1)).sub b).add
    (tendsto_const_nhds (x := rank (F U)))
  rw [sub_self,zero_add] at c
  refine c.congr' (Eventually.of_forall fun n => ?_)
  change a (n+1) - a n + rank (F U) = increment D F (n+1)
  simp only [a,add_one hd cl,Nat.cast_succ]
  ring

theorem intrinsic_bound (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X)
    {q : ℝ} (hq : 1 ≤ q) :
    q * (rank (F X) - rank (F U)) ≤ overhead D U F + Fintype.card K * History.curve D X q := by
  obtain ⟨n,t,ht,rfl⟩ := History.split_length hq
  have c := blend_le ht (spending hd cl l hu hf n) (spending hd cl l hu hf (n+1))
  rw [blend,blend,Nat.cast_succ] at c
  have f := History.per_input hx ht hd cl keep (named hd cl F (n+1))
  rw [profit,charge,prefix_eq hd cl,blend] at f
  have g := mul_le_mul_of_nonneg_left (recorded_hull hd cl hf hx keep (n+1)) (zero_le_one.trans hq)
  unfold width at c
  linarith only [c,f,g]

#print axioms marginal_lower
#print axioms increasing
#print axioms asymptotic
#print axioms marginal_limit
#print axioms intrinsic_bound

end Graviterra.ScalarIteration.Signal
end
