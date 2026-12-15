import TetraStereo.Combinatorics.UniversalFlipPivotMove
import TetraStereo.Combinatorics.UniversalFlipHinge

/-!
# Opening a coincident spoke on a cycle

A zero diagonal from vertex zero to an interior vertex is removable by
an edge-preserving motion if the two incident edges are nonzero. First
turn the closed prefix until the incident rays are perpendicular, then
release the tip. Other distances to vertex zero are preserved by the
turn and do not change in the second move.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Cone

open HexagonStrip
open scoped InnerProductSpace

variable {n : ℕ}

theorem pivot_distances (p : Fin (n+3) → V) (k : Fin (n+3)) (hk : 2 ≤ k.val)
    (last : k.val ≤ n+1) (eq : p k = p 0) (ne : ∀ i, p i ≠ p (i+1)) :
    ∃ q, JoinedIn {z | sameEdges p z} p q ∧ q k ≠ q 0 ∧
      ∀ i, i ≠ k → ‖q i - q 0‖ = ‖p i - p 0‖ := by
  let u : Fin (n+3) := ⟨k.val-1,by omega⟩
  have lt : u.val < k.val := by change k.val-1 < k.val; omega
  have hu : u+1 = k := by
    apply Fin.ext
    rw [Fin.val_add_eq_ite,Fin.val_one]
    change (if n+3 ≤ k.val-1+1 then k.val-1+1-(n+3) else k.val-1+1) = k.val
    split <;> omega
  have ku : u ≠ k := fun h => lt.ne (congrArg Fin.val h)
  have ge : ¬ (k+1).val < k.val := by
    rw [Fin.val_add_eq_ite,Fin.val_one]
    split <;> omega
  have nk : (0 : Fin (n+3)) ≠ k := by
    intro e
    have z : k.val = 0 := congrArg Fin.val e.symm
    omega
  have ha : p u ≠ p 0 := by rw [← eq,← hu]; exact ne u
  have hb : p (k+1) ≠ p 0 := by rw [← eq]; exact (ne k).symm
  obtain ⟨R,start,cont,orth⟩ := turn (p 0) (p u) (p (k+1)) ha hb
  let r := rotatePrefix p k (R 1)
  have path : JoinedIn {z | sameEdges p z} p r := rotatePrefix_path p k eq R start cont
  have fix : r k = p 0 := (rotatePrefix_k p k _).trans eq
  have right : r (k+1) = p (k+1) := if_neg ge
  have left : r u ≠ p 0 := rotatePrefix_ne p k _ u ha
  have angle : ⟪r u - p 0,r (k+1) - p 0⟫_ℝ = 0 := by
    rw [right,show r u = p 0 + R 1 (p u-p 0) from if_pos lt,add_sub_cancel_left]
    exact orth
  obtain ⟨y,ny,walk⟩ := unpin (p 0) (r u) (r (k+1)) left (right ▸ hb) angle
  rw [← fix] at walk
  have move := moveTip r k hu ku walk
  have he : sameEdges p r := path.target_mem
  refine ⟨_,path.trans (move.mono fun z hz => he.trans hz),?_,?_⟩
  · simpa only [Function.update_self,Function.update_of_ne nk,r,rotatePrefix_zero] using ny
  intro i hi
  rw [Function.update_of_ne hi,Function.update_of_ne nk]
  change ‖rotatePrefix p k (R 1) i - rotatePrefix p k (R 1) 0‖ = _
  rw [rotatePrefix_zero]
  unfold rotatePrefix
  split
  · rw [add_sub_cancel_left,(R 1).norm_map]
  rfl

theorem pivot (p : Fin (n+3) → V) (k : Fin (n+3)) (hk : 2 ≤ k.val)
    (last : k.val ≤ n+1) (eq : p k = p 0) (ne : ∀ i, p i ≠ p (i+1)) :
    ∃ q, JoinedIn {z | sameEdges p z} p q ∧ q k ≠ q 0 ∧
      ∀ i, p i ≠ p 0 → q i ≠ q 0 := by
  obtain ⟨q,path,neq,d⟩ := pivot_distances p k hk last eq ne
  refine ⟨q,path,neq,fun i hi hq => ?_⟩
  have e := d i (by rintro rfl; exact hi eq)
  rw [hq,sub_self,norm_zero] at e
  exact hi (sub_eq_zero.mp (norm_eq_zero.mp e.symm))

assert_kernel_only pivot_distances
assert_kernel_only pivot

end TetraStereo.Combinatorics.Universal.Flip.Cone
