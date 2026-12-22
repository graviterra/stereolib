import TetraStereo.Gaussian.ScalarRetag
import TetraStereo.Gaussian.ScalarRealCalibration

/-!
# Graviterra — covariance of a marked profile under a change of basis

The change of basis needs an arithmetic graph. It carries an entire
old diagram, and the marked operator is transported at the same time.
-/

noncomputable section
namespace Graviterra.Retag

open Set Function Hat ScalarTerms ScalarTable ScalarChain ScalarIteration
variable {S : Hat.System} {J : Type} [Fintype J] {D E : Old (Space S)}
  {T : Space S ≃+ Space S} {X Y : Space S →+ Space S} {n : ℕ}
  {P : Set (Index n J → Space S)}
  (g : (ambient S).alg.has (ScalarTerms.graph T))
  (comm : ∀ x, T (X x) = Y (T x))

omit [Fintype J] in
theorem pull_fibre : fibre (pull T P) = pull T (fibre P) := by
  ext v
  refine and_congr_right fun _ => ?_
  change select prev v = 0 ↔ T ∘ select prev v = 0
  rw [funext_iff,funext_iff]
  exact forall_congr' fun i => (map_eq_zero_iff T T.injective).symm

include comm in
omit [Fintype J] in
theorem pull_list : list X (pull T P) = pull T (list Y P) := by
  ext v
  refine and_congr_right fun _ => ?_
  rw [res_zero,res_zero]
  refine forall_congr' fun j => ?_
  change v (next j) = X (v (prev j)) ↔ T (v (next j)) = Y (T (v (prev j)))
  rw [← comm,T.injective.eq_iff]

include g comm

theorem profit_eq (t : ℝ) (hy : (ambient S).alg.has (ScalarTerms.graph Y))
    {P : Set (Index (n+1) J → Space S)} (hp : (ambient S).alg.has P) :
    profit X t (pull T P) = profit Y t P := by
  rw [History.discounted (has g hp),History.discounted hp,pull_fibre,pull_list comm,
    rank_eq g (labeled hy hp),rank_eq g (fibre_has hp),rank_eq g hp]

theorem profile_le (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
    (he : InAmbient (ambient S) E) (ce : ScalarGenerated.Closed (ambient S) E)
    (hx : (ambient S).alg.has (ScalarTerms.graph X)) (kx : Preserves D X)
    (hy : (ambient S).alg.has (ScalarTerms.graph Y)) (ky : Preserves E Y)
    (maps : ∀ {K : Type} [Fintype K] {Q : Set (K → Space S)}, E.has Q → D.has (pull T Q)) :
    History.curve E Y ≤ History.curve D X := by
  intro q
  rcases le_total q 1 with a|a
  · rw [History.vanish hd cl kx _ a,History.vanish he ce ky _ a]
  obtain ⟨m,t,ht,rfl⟩ := History.split_length a
  apply (History.upper_iff he ce hy ky ht).mpr
  intro Q hq
  rw [← profit_eq g comm t hy (he hq)]
  exact History.test_le hd cl hx kx ht (maps hq)

#print axioms pull_fibre
#print axioms pull_list
#print axioms profit_eq
#print axioms profile_le

end Graviterra.Retag
end
