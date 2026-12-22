import TetraStereo.Gaussian.ScalarReconstruction
import TetraStereo.Gaussian.ScalarColumnWindow

/-!
# Graviterra — least old relations containing specified histories

Fix a set of possible initial data. At each length take the least old
relation containing their trajectories. Each prefix is exactly the
previous relation. The shifted projection lies inside that same
relation because X preserves all old predicates.
-/

noncomputable section
namespace Graviterra.ScalarIteration.History

open Set Function Hat ScalarTerms ScalarTable Reconstruction
variable {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S}
  {J : Type} [Fintype J] {K : Set (J → Space S)} {n : ℕ}

def envelope (D : Old (Space S)) (X : Space S →+ Space S) (K : Set (J → Space S)) (n : ℕ) :=
  meetsOf D ((fun v => column X v n) '' K)

omit [Fintype J] in
theorem contains {x : J → Space S} (h : x ∈ K) :
    column X x n ∈ envelope D X K n :=
  fun _ _ sub => sub ⟨x,h,rfl⟩

omit [Fintype J] in
theorem minimal {P : Set (Index n J → Space S)} (hp : D.has P)
    (h : ∀ x ∈ K, column X x n ∈ P) : envelope D X K n ⊆ P :=
  fun _ e => e P hp (image_subset_iff.mpr h)

theorem rank_supported (hx : (ambient S).alg.has (ScalarTerms.graph X))
    (hk : (ambient S).alg.has K) {P : Set (Index n J → Space S)}
    (hp : (ambient S).alg.has P) (h : ∀ x ∈ K, column X x n ∈ P) :
    rank K ≤ rank (list X P) := by
  have a := labeled hx hp
  have b := select_has (ambient S).alg (first (n := n) (J := J))
  have c : K ⊆ select first '' list X P := by
    intro x g
    exact ⟨_,⟨h x g,(res_zero _ _ _ _).mpr fun p => iterate_succ_apply' X p.1.val _⟩,rfl⟩
  exact (mono (ranks S) hk (image_has b a) c).trans (by
    have z : rank (list X P) = rank (select first '' list X P) +
        rank (part (select first) (list X P)) := nullity (ranks S) b a
    exact (le_add_of_nonneg_right (nonneg (ranks S) (part_has b a))).trans_eq z.symm)

variable (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (keep : Preserves D X)
include hd cl

theorem old (K : Set (J → Space S)) (X : Space S →+ Space S) (n : ℕ) :
    D.has (envelope D X K n) := least hd cl _

theorem truncate : select prev '' envelope D X K (n+1) = envelope D X K n := by
  have h := old hd cl K X
  apply Subset.antisymm
  · exact image_subset_iff.mpr (minimal (D.pull prev (h n)) fun _ e => contains e)
  apply minimal (ScalarMatrixRules.map_image (select_has D prev) (h _))
  exact fun _ e => ⟨_,contains e,rfl⟩

include keep
theorem suffix : select next '' envelope D X K (n+1) ⊆ envelope D X K n := by
  refine image_subset_iff.mpr (minimal (D.pull next (old hd cl K X n)) ?_)
  intro x h
  have e : select next (column X x (n+1)) = X ∘ column X x n :=
    funext fun p => iterate_succ_apply' X p.1.val _
  rw [mem_preimage,e]
  exact keep (old hd cl K X n) _ (contains h)

theorem narrower :
    rank (fibre (envelope D X K (n+1))) ≤ rank (fibre (envelope D X K n)) := by
  have a := old hd cl K X
  refine le_trans ?_ (smaller_fibre (hd (a n)))
  apply mono (ranks S) (fibre_has (hd (a _))) (fibre_has (hd (old_window (a n))))
  intro v hv
  refine ⟨⟨?_,suffix hd cl keep ⟨v,hv.1,rfl⟩⟩,hv.2⟩
  change select prev v ∈ envelope D X K n
  rw [← truncate hd cl]
  exact ⟨_,hv.1,rfl⟩

#print axioms contains
#print axioms minimal
#print axioms rank_supported
#print axioms truncate
#print axioms suffix
#print axioms narrower

end Graviterra.ScalarIteration.History
end
