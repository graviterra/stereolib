import TetraStereo.Gaussian.ScalarRealCurve
import TetraStereo.Gaussian.ScalarColumnFraction

/-!
# Graviterra — exact agreement with the fractional experiment

Every supporting line lies below the profit of an old history at
the specified length. Conversely, for any old relation its true
starting points supply a line above its profit.
-/

noncomputable section
namespace Graviterra.ScalarIteration.History

open Set Function Hat ScalarTerms ScalarTable
variable {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S}
  {K : Set (Unit → Space S)} {n : ℕ} {t : ℝ} {P : Set (Index (n+1) Unit → Space S)}
  (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (hx : (ambient S).alg.has (ScalarTerms.graph X))
  (keep : Preserves D X) (ht : t ∈ Icc (0:ℝ) 1)

theorem zero_test {J : Type} [Fintype J] :
    profit X t ({0} : Set (Index (n+1) J → Space S)) = 0 := by
  have e : list X ({0} : Set (Index (n+1) J → Space S)) = {0} :=
    Subset.antisymm (fun _ h => h.1)
      (singleton_subset_iff.mpr ⟨rfl,(residual prev next X).map_zero⟩)
  rw [profit,e,charge,image_singleton,AddMonoidHom.map_zero]
  have a {J : Type} [Fintype J] : rank ({0} : Set (J → Space S)) = 0 := (ranks S).empty
  simp only [blend,a,mul_zero,add_zero,sub_zero]

include hd cl

theorem value (K : Set (Unit → Space S)) (n : ℕ) (t : ℝ) :
    line D X K n ((n:ℝ)+1+t) =
      ((n:ℝ)+1+t)*rank K - charge t (envelope D X K (n+1)) := by
  rw [line,charge_eq t (hd (old hd cl _ _ _)),truncate hd cl,add_sub_cancel_left]
  rfl

include hx keep ht

theorem under_test (hk : (ambient S).alg.has K) (n j : ℕ) :
    line D X K j ((n:ℝ)+1+t) ≤ profit X t (envelope D X K (n+1)) := by
  have a := upper (K := K) hd cl keep j n
  have b := upper (K := K) hd cl keep j (n+1)
  rw [Nat.cast_succ] at b
  have c := blend_le ht a b
  have d : charge t (envelope D X K (n+1)) ≤
      cost D X K j + (((n:ℝ)+1+t)-((j:ℝ)+1))*marginal D X K (j+1) := by
    rw [charge,truncate hd cl]
    refine c.trans_eq ?_
    rw [blend]
    ring
  rw [line,profit]
  exact sub_le_sub (mul_le_mul_of_nonneg_left (rank_supported hx hk
    (hd (old hd cl K X _)) (fun _ h => contains h)) (add_nonneg (by positivity) ht.1)) d

theorem test_le (hp : D.has P) :
    profit X t P ≤ curve D X ((n:ℝ)+1+t) := by
  let K := select first '' list X P
  have f := select_has (ambient S).alg (first (n := n+1) (J := Unit))
  have hk := image_has f (labeled hx (hd hp))
  have e : rank (list X P) = rank K := by
    apply select_rank (ranks S) (labeled hx (hd hp))
    intro v hv h
    rw [← as_column hv,h]
    funext p
    exact iterate_fixed X.map_zero _
  have inc : envelope D X K (n+1) ⊆ P := by
    apply minimal hp
    rintro _ ⟨v,hv,rfl⟩
    rw [as_column hv]
    exact hv.1
  have a : 1 ≤ (n:ℝ)+1+t := by linarith only [Nat.cast_nonneg (α := ℝ) n,ht.1]
  apply le_trans _ (minorant hd cl keep hk n a)
  rw [value hd cl,profit,e]
  have p := hd (old hd cl K X (n+1))
  have g := select_has (ambient S).alg (prev (J := Unit) (n := n+1))
  exact sub_le_sub le_rfl (blend_le ht (mono (ranks S) (image_has g p)
    (image_has g (hd hp)) (image_mono inc)) (mono (ranks S) p (hd hp) inc))

theorem upper_iff {a : ℝ} :
    curve D X ((n:ℝ)+1+t) ≤ a ↔
    ∀ P : Set (Index (n+1) Unit → Space S), D.has P → profit X t P ≤ a := by
  refine ⟨fun h _ hp => (test_le hd cl hx keep ht hp).trans h,fun h => below ?_⟩
  rintro _ (rfl|⟨K,j,hk,_,rfl⟩)
  · exact zero_test.symm.trans_le (h _ (bot_has D))
  exact (under_test hd cl hx keep ht hk n j).trans (h _ (old hd cl _ _ _))

#print axioms zero_test
#print axioms value
#print axioms under_test
#print axioms test_le
#print axioms upper_iff

end Graviterra.ScalarIteration.History
end
