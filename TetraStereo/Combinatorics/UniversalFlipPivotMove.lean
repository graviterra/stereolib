import TetraStereo.Combinatorics.UniversalFlipPivotBase
import Mathlib.Topology.Connected.PathConnected

/-!
# Two elementary moves preserving every cyclic edge

If a site coincides with vertex zero, its prefix is a closed chain.
Rotating that prefix about the coincident site preserves every edge
and every distance to vertex zero. Afterwards only the coincident
site moves, keeping its two adjacent distances fixed.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Cone

open HexagonStrip UniversalStereo.Shape
open scoped InnerProductSpace unitInterval

variable {n : ℕ}

private theorem succ_val (i : Fin (n+3)) :
    (i+1).val = if n+3 ≤ i.val+1 then i.val+1-(n+3) else i.val+1 := by
  rw [Fin.val_add_eq_ite,Fin.val_one]

noncomputable def rotatePrefix (p : Fin (n+3) → V) (k : Fin (n+3)) (R : Motion)
    (i : Fin (n+3)) : V :=
  if i.val < k.val then p 0 + R (p i - p 0) else p i

variable (p : Fin (n+3) → V) (k : Fin (n+3))

@[simp] theorem rotatePrefix_zero (R : Motion) : rotatePrefix p k R 0 = p 0 := by
  simp [rotatePrefix]

@[simp] theorem rotatePrefix_k (R : Motion) : rotatePrefix p k R k = p k := by
  simp [rotatePrefix]

theorem rotatePrefix_ne (R : Motion) (i : Fin (n+3)) (ne : p i ≠ p 0) :
    rotatePrefix p k R i ≠ p 0 := by
  unfold rotatePrefix
  split
  · simpa [sub_eq_zero] using (show R (p i - p 0) ≠ 0 from
      (map_ne_zero_iff R R.injective).mpr (sub_ne_zero.mpr ne))
  exact ne

theorem rotatePrefix_edges (eq : p k = p 0) (R : Motion) :
    sameEdges p (rotatePrefix p k R) := by
  have left (i : Fin (n+3)) (h : i.val ≤ k.val) :
      rotatePrefix p k R i = p 0 + R (p i - p 0) := by
    rcases h.eq_or_lt with e|lt
    · have u := Fin.ext e
      rw [u,rotatePrefix_k,eq,sub_self,map_zero,add_zero]
    exact if_pos lt
  intro i
  have h := succ_val i
  split at h
  · have z : i + 1 = 0 := Fin.ext (by change (i+1).val = 0; omega)
    have ge : ¬ i.val < k.val := by omega
    rw [z,rotatePrefix_zero,show rotatePrefix p k R i = p i from if_neg ge]
  by_cases hi : i.val < k.val
  · rw [left i hi.le,left (i+1) (by omega),add_sub_add_left_eq_sub,
      ← map_sub,sub_sub_sub_cancel_right,R.norm_map]
  have ge : ¬ (i+1).val < k.val := by omega
  rw [show rotatePrefix p k R i = p i from if_neg hi,
    show rotatePrefix p k R (i+1) = p (i+1) from if_neg ge]

theorem rotatePrefix_path (eq : p k = p 0) (R : I → Motion) (src : R 0 = 1)
    (cont : ∀ z : V, Continuous fun t => R t z) :
    JoinedIn {z | sameEdges p z} p (rotatePrefix p k (R 1)) := by
  let f (t : I) := rotatePrefix p k (R t)
  have cf : Continuous f := by
    apply continuous_pi
    intro i
    by_cases h : i.val < k.val
    · simpa only [f,rotatePrefix,if_pos h] using
        (continuous_const.add (cont (p i - p 0)) :
          Continuous (fun t => p 0 + R t (p i - p 0)))
    simp only [f,rotatePrefix,if_neg h]
    exact continuous_const
  have e : f 0 = p := by
    funext i
    simp only [f,rotatePrefix,src]
    split
    · change p 0 + (p i - p 0) = p i
      abel
    rfl
  exact ⟨⟨⟨f,cf⟩,e,rfl⟩,fun t => rotatePrefix_edges p k eq (R t)⟩

/-- Changing one vertex along a circle of constant incident lengths. -/
theorem moveTip {u : Fin (n+3)} (hu : u+1 = k) (hu' : u ≠ k)
    {y : V} (walk : JoinedIn {z : V | ‖z-p u‖ = ‖p k-p u‖ ∧
      ‖z-p (k+1)‖ = ‖p k-p (k+1)‖} (p k) y) :
    JoinedIn {z | sameEdges p z} p (Function.update p k y) := by
  let f (x : V) := Function.update p k x
  have cf : Continuous f := by
    apply continuous_pi
    intro i
    by_cases h : i = k
    · simpa [f,h] using (continuous_id : Continuous (id : V → V))
    simp only [f,Function.update_of_ne h]
    exact continuous_const
  have src : f (p k) = p := Function.update_eq_self _ _
  have lift := walk.map cf
  rw [src] at lift
  refine lift.mono ?_
  rintro _ ⟨x,⟨a,b⟩,rfl⟩ i
  by_cases h : i = k
  · subst i
    simpa [f] using b
  by_cases g : i+1 = k
  · have e : i = u := add_right_cancel (g.trans hu.symm)
    subst i
    simp only [hu,f,Function.update_of_ne hu',Function.update_self]
    rw [norm_sub_rev,a,norm_sub_rev]
  simp [f,Function.update_of_ne h,Function.update_of_ne g]

assert_kernel_only rotatePrefix_ne
assert_kernel_only rotatePrefix_edges
assert_kernel_only rotatePrefix_path
assert_kernel_only moveTip

end TetraStereo.Combinatorics.Universal.Flip.Cone
