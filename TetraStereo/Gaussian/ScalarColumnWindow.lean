import TetraStereo.Gaussian.ScalarSlope

/-!
# Graviterra — extending an old window by one entry

Impose the same old relation on both consecutive windows. Any true
trajectory in the original window extends. The rank needed for the
last entry can only decrease.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S}
  {J : Type} [Fintype J] {n : ℕ} {P : Set (Index n J → Space S)}

def window (P : Set (Index n J → Space S)) : Set (Index (n+1) J → Space S) :=
  (select prev ⁻¹' P) ∩ (select next ⁻¹' P)

def fibre (P : Set (Index n J → Space S)) := part (select prev) P

theorem old_window (hp : D.has P) : D.has (window P) :=
  D.cap (D.pull prev hp) (D.pull next hp)

theorem fibre_has (hp : (ambient S).alg.has P) : (ambient S).alg.has (fibre P) :=
  part_has (select_has (ambient S).alg prev) hp

theorem terminal_rank (hp : (ambient S).alg.has P) :
    rank (fibre P) = rank (select last '' fibre P) := by
  apply select_rank (ranks S) (fibre_has hp)
  intro v hv h
  funext ⟨i,j⟩
  induction i using Fin.lastCases with
  | last => exact congrFun h j
  | cast k => exact congrFun hv.2 (k,j)

theorem smaller_fibre (hp : (ambient S).alg.has P) :
    rank (fibre (window P)) ≤ rank (fibre P) := by
  rw [terminal_rank (old_window hp),terminal_rank hp]
  apply mono (ranks S)
    (image_has (select_has (ambient S).alg last) (fibre_has (old_window hp)))
    (image_has (select_has (ambient S).alg last) (fibre_has hp))
  rintro _ ⟨w,hw,rfl⟩
  refine ⟨select next w,⟨hw.1.2,?_⟩,rfl⟩
  exact funext fun p => congrFun hw.2 (p.1.succ,p.2)

theorem window_budget (hp : (ambient S).alg.has P) :
    rank (window P) ≤ rank P + rank (fibre (window P)) := by
  have f := select_has (ambient S).alg (prev (J := J) (n := n+1))
  exact (nullity (ranks S) f (old_window hp)).trans_le (add_le_add
    (mono (ranks S) (image_has f (old_window hp)) hp (image_subset_iff.mpr (fun _ h => h.1)))
    le_rfl)

omit [Fintype J] in
theorem as_column {v : Index n J → Space S} (h : v ∈ list X P) :
    column X (select first v) n = v := by
  funext ⟨i,j⟩
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    exact (iterate_succ_apply' X i.val (v (0,j))).trans
      ((congrArg X ih).trans ((res_zero _ _ _ _).mp h.2 (i,j)).symm)

theorem extend_list (hp : D.has P) (keep : Preserves D X) :
    list X P ⊆ select prev '' list X (window P) := by
  intro v hv
  let w := column X (select first v) (n+1)
  have e : select prev w = v := as_column hv
  have right : select next w = X ∘ v := by
    funext p
    exact (iterate_succ_apply' X p.1.val _).trans (congrArg X (congrFun e p))
  refine ⟨w,⟨⟨?_,?_⟩,?_⟩,e⟩
  · rw [mem_preimage,e]
    exact hv.1
  · rw [mem_preimage,right]
    exact keep hp _ hv.1
  exact (res_zero _ _ _ _).mpr (fun p => iterate_succ_apply' X p.1.val _)

theorem more_lists (hd : InAmbient (ambient S) D) (hx : (ambient S).alg.has (ScalarTerms.graph X))
    (hp : D.has P) (keep : Preserves D X) :
    rank (list X P) ≤ rank (list X (window P)) := by
  have f := select_has (ambient S).alg (prev (J := J) (n := n+1))
  have w := labeled hx (hd (old_window hp))
  have eq : rank (list X (window P)) = rank (select prev '' list X (window P)) := by
    apply select_rank (ranks S) w
    intro v hv h
    apply split h
    exact funext fun j => ((res_zero _ _ _ _).mp hv.2 (Fin.last n,j)).trans
      ((congrArg X (congrFun h (Fin.last n,j))).trans X.map_zero)
  rw [eq]
  exact mono (ranks S) (labeled hx (hd hp)) (image_has f w) (extend_list hp keep)

#print axioms smaller_fibre
#print axioms window_budget
#print axioms as_column
#print axioms more_lists

end Graviterra.ScalarIteration
end
