import TetraStereo.Combinatorics.UniversalFlipCycleAll

/-!
# Opening coincident spokes without shortening any initial radius

The closed prefix rotates about vertex zero, hence preserves every
radius at every time. The subsequent release changes only a radius
that started at zero. A lower bound on any spoke therefore survives
the entire preparation, even at a boundary endpoint.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Cone

open HexagonStrip UniversalStereo.Shape
open scoped InnerProductSpace unitInterval

variable {n : ℕ} {p q : Fin (n+3) → V}

private def far (p : Fin (n+3) → V) :=
  {y | sameEdges p y ∧ ∀ i, ‖p 0-p i‖ ≤ ‖y 0-y i‖}

private theorem far_trans (pq : q ∈ far p) : far q ⊆ far p :=
  fun _ h => ⟨pq.1.trans h.1,fun i => (pq.2 i).trans (h.2 i)⟩

private theorem rotate_far (k : Fin (n+3)) (eq : p k = p 0)
    (R : I → Motion) (src : R 0 = 1) (cont : ∀ z : V, Continuous fun t => R t z) :
    JoinedIn (far p) p (rotatePrefix p k (R 1)) := by
  let f (t : I) := rotatePrefix p k (R t)
  have cf : Continuous f := by
    apply continuous_pi
    intro i
    by_cases h : i.val < k.val
    · simp only [f,rotatePrefix,if_pos h]
      exact continuous_const.add (cont _)
    simp only [f,rotatePrefix,if_neg h]
    exact continuous_const
  have start : f 0 = p := by
    funext i
    simp only [f,rotatePrefix,src]
    split
    · change p 0 + (p i - p 0) = p i
      module
    rfl
  refine ⟨⟨⟨f,cf⟩,start,rfl⟩,fun t => ⟨rotatePrefix_edges p k eq (R t),fun i => ?_⟩⟩
  change ‖p 0 - p i‖ ≤ ‖rotatePrefix p k (R t) 0 - rotatePrefix p k (R t) i‖
  rw [rotatePrefix_zero,norm_sub_rev (p 0) (rotatePrefix _ _ _ i),norm_sub_rev (p 0) (p i)]
  unfold rotatePrefix
  split
  · rw [add_sub_cancel_left,(R t).norm_map]
  exact le_rfl

private theorem tip_far (k u : Fin (n+3)) (hu : u+1 = k) (ku : u ≠ k)
    (nk : 0 ≠ k) (eq : p k = p 0) {y : V}
    (walk : JoinedIn {z : V | ‖z-p u‖ = ‖p k-p u‖ ∧
      ‖z-p (k+1)‖ = ‖p k-p (k+1)‖} (p k) y) :
    JoinedIn (far p) p (Function.update p k y) := by
  have update : Continuous (fun x => Function.update p k x) :=
    continuous_const.update k continuous_id
  have path := (isPathConnected_pathComponentIn walk.source_mem).joinedIn _
    (mem_pathComponentIn_self walk.source_mem) _ walk
  have lift := path.map update
  rw [Function.update_eq_self] at lift
  refine lift.mono ?_
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨(moveTip p k hu ku hx).target_mem,fun i => ?_⟩
  by_cases hi : i = k
  · rw [hi,eq,sub_self,norm_zero]
    exact norm_nonneg _
  simp [Function.update_of_ne hi,Function.update_of_ne nk]

private theorem release_far (ne : ∀ i, p i ≠ p (i+1)) (k : Fin (n+3))
    (lo : 2 ≤ k.val) (hi : k.val ≤ n+1) (eq : p k = p 0) :
    ∃ z, JoinedIn (far p) p z ∧ z k ≠ z 0 := by
  let u : Fin (n+3) := ⟨k.val-1,by omega⟩
  have lt : u.val < k.val := by change k.val-1 < k.val; omega
  have hu : u+1 = k := by
    apply Fin.ext
    rw [Fin.val_add_eq_ite,Fin.val_one]
    change (if n+3 ≤ k.val-1+1 then k.val-1+1-(n+3) else k.val-1+1) = k.val
    split <;> omega
  have ge : ¬ (k+1).val < k.val := by
    rw [Fin.val_add_eq_ite,Fin.val_one]
    split <;> omega
  have nk : (0 : Fin (n+3)) ≠ k := fun e => by
    have : k.val = 0 := congrArg Fin.val e.symm
    omega
  obtain ⟨R,start,cont,orth⟩ := turn_any (p 0) (p u) (p (k+1))
  let r := rotatePrefix p k (R 1)
  have path : JoinedIn (far p) p r := rotate_far k eq R start cont
  have fix : r k = r 0 := by simp [r,eq]
  have angle : ⟪r u - r k,r (k+1) - r k⟫_ℝ = 0 := by
    rw [fix,show r 0 = p 0 from rotatePrefix_zero _ _ _,
      show r (k+1) = p (k+1) from if_neg ge,
      show r u = p 0 + R 1 (p u-p 0) from if_pos lt,add_sub_cancel_left]
    exact orth
  have good := path.target_mem.1.ne ne
  obtain ⟨y,ny,walk⟩ := unpin (r k) (r u) (r (k+1))
    (hu ▸ good u) (good k).symm angle
  have step := tip_far k u hu (fun h => lt.ne (congrArg Fin.val h)) nk fix walk
  refine ⟨_,path.trans (step.mono (far_trans path.target_mem)),?_⟩
  rw [Function.update_self,Function.update_of_ne nk,← fix]
  exact ny

theorem open_far (ne : ∀ i, p i ≠ p (i+1)) :
    ∃ z, JoinedIn {y | sameEdges p y ∧ ∀ i, ‖p 0-p i‖ ≤ ‖y 0-y i‖} p z ∧ Spokes (cycle n) z := by
  suffices aux : ∀ fs : List (Tri (Fin (n+3))), fs ⊆ (cycle n).dropLast →
      ∃ z, JoinedIn (far p) p z ∧ ∀ e ∈ fs, z (e 0) ≠ z (e 1) from aux _ (fun _ h => h)
  intro fs sub
  induction fs with
  | nil => exact ⟨p,JoinedIn.refl ⟨sameEdges.refl _,fun _ => le_rfl⟩,by simp⟩
  | cons e fs ih =>
    obtain ⟨z,path,hz⟩ := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    obtain ⟨a,lo,hi⟩ := cycle_spoke n e (sub List.mem_cons_self)
    by_cases bad : z (e 1) = z 0
    · obtain ⟨w,step,diff⟩ := release_far (path.target_mem.1.ne ne) (e 1) lo hi bad
      refine ⟨w,path.trans (step.mono (far_trans path.target_mem)),?_⟩
      intro f hf
      obtain ⟨b,_,_⟩ := cycle_spoke n f (sub hf)
      rw [b]
      rcases List.mem_cons.mp hf with rfl|h
      · exact diff.symm
      have g := hz f h
      rw [b] at g
      exact sub_ne_zero.mp (norm_pos_iff.mp
        ((norm_pos_iff.mpr (sub_ne_zero.mpr g)).trans_le (step.target_mem.2 _)))
    refine ⟨z,path,?_⟩
    intro f hf
    rcases List.mem_cons.mp hf with rfl|h
    · rw [a]
      exact Ne.symm bad
    exact hz _ h

assert_kernel_only rotate_far
assert_kernel_only tip_far
assert_kernel_only release_far
assert_kernel_only open_far

end TetraStereo.Combinatorics.Universal.Flip.Cone
