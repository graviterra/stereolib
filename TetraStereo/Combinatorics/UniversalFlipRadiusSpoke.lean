import TetraStereo.Combinatorics.UniversalFlipRadiusEdge

/-!
# Simultaneous upper bounds on all spokes of a polygon

Each oriented spoke is a sum of the side displacements on one arc,
and the negative sum on the complementary arc. Thus a continuous
section attaining the shorter arc lengths maximizes *every* spoke
simultaneously. A lower bound at any spoke becomes two linear
inequalities on the ordinary side lengths.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Cone

open HexagonStrip
variable {n : ℕ}

noncomputable def forwardArc (l : Fin (n+3) → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (n+3) => j.val < k), l j

noncomputable def returnArc (l : Fin (n+3) → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (n+3) => ¬ j.val < k), l j

theorem arc_sum (l : Fin (n+3) → ℝ) (k : ℕ) :
    forwardArc l k + returnArc l k = ∑ j, l j :=
  Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (n+3) => j.val < k) l

theorem radius_eq_min (l : Fin (n+3) → ℝ) (k : ℕ) :
    radius l k = min (forwardArc l k) (returnArc l k) := by
  change min (forwardArc l k) ((∑ j, l j) - forwardArc l k) = _
  rw [← arc_sum l k,add_sub_cancel_left]

theorem le_radius_iff (l : Fin (n+3) → ℝ) (k : ℕ) (d : ℝ) :
    d ≤ radius l k ↔ d ≤ forwardArc l k ∧ d ≤ returnArc l k := by
  rw [radius_eq_min,le_min_iff]

private theorem arc_displacement (p : Fin (n+3) → V) (k : ℕ) (hk : k < n+3) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin (n+3) => j.val < k), (p j-p (j+1))) =
      p 0-p ⟨k,hk⟩ := by
  induction k with
  | zero =>
    have e : (⟨0,hk⟩ : Fin (n+3)) = 0 := rfl
    simp [e]
  | succ k ih =>
    let i : Fin (n+3) := ⟨k,by omega⟩
    have eq : (Finset.univ.filter (fun j : Fin (n+3) => j.val < k+1)) =
        insert i (Finset.univ.filter (fun j : Fin (n+3) => j.val < k)) := by
      ext j
      simp [Fin.ext_iff,i]
      omega
    have next : i + 1 = ⟨k+1,hk⟩ := by
      apply Fin.ext
      rw [Fin.val_add_eq_ite,Fin.val_one]
      simp [i,not_le.mpr hk]
    rw [eq,Finset.sum_insert (by simp [i]),ih (by omega),next]
    change p i - p ⟨k+1,hk⟩ + (p 0 - p i) = _
    module

theorem spoke_le_radius (p : Fin (n+3) → V) (i : Fin (n+3)) :
    ‖p 0-p i‖ ≤ radius (fun j => ‖p j-p (j+1)‖) i.val := by
  let f (j : Fin (n+3)) := p j-p (j+1)
  let pred (j : Fin (n+3)) := j.val < i.val
  have shifted : (∑ j, p (j+1)) = ∑ j, p j :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin (n+3))) p
  have closed : ∑ j, f j = 0 := by
    unfold f
    rw [Finset.sum_sub_distrib,shifted,sub_self]
  have there : ∑ j ∈ Finset.univ.filter pred, f j = p 0-p i :=
    arc_displacement p i.val i.isLt
  have split := Finset.sum_filter_add_sum_filter_not Finset.univ pred f
  rw [there,closed] at split
  have a := norm_sum_le (Finset.univ.filter pred) f
  have b := norm_sum_le (Finset.univ.filter (fun j => ¬ pred j)) f
  rw [there] at a
  rw [eq_neg_of_add_eq_zero_right split,norm_neg] at b
  exact (le_radius_iff _ _ _).mpr ⟨a,b⟩

assert_kernel_only arc_sum
assert_kernel_only radius_eq_min
assert_kernel_only le_radius_iff
assert_kernel_only spoke_le_radius

end TetraStereo.Combinatorics.Universal.Flip.Cone
