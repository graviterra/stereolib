import TetraStereo.Combinatorics.HexagonStrip

/-!
# A continuous choice of fan radii for every admissible cycle

Use the shorter of the two perimeter arcs from vertex zero to each
other vertex. Each consecutive pair of radii and the intervening side
are the three distances of a triangle in the cycle metric. The bound
on the longest side guarantees that an adjacent distance is its own
side length. Equality permits a degenerate triangle.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Cone

variable {n : ℕ} {l : Fin (n+3) → ℝ}

/-- Positive side lengths with no side longer than all the others combined. -/
def Admissible (l : Fin (n+3) → ℝ) : Prop := ∀ i, 0 < l i ∧ 2*l i ≤ ∑ j, l j

private noncomputable def arc (l : Fin (n+3) → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (n+3) => j.val < k), l j

noncomputable def radius (l : Fin (n+3) → ℝ) (k : ℕ) : ℝ :=
  min (arc l k) ((∑ j, l j) - arc l k)

private theorem arc_step (l : Fin (n+3) → ℝ) {k : ℕ} (hk : k < n+3) :
    arc l (k+1) = arc l k + l ⟨k,hk⟩ := by
  have eq : (Finset.univ.filter (fun j : Fin (n+3) => j.val < k+1)) =
      insert ⟨k,hk⟩ (Finset.univ.filter (fun j : Fin (n+3) => j.val < k)) := by
    ext j
    simp [Fin.ext_iff]
    omega
  unfold arc
  rw [eq,Finset.sum_insert (by simp),add_comm]

theorem radius_one (hl : Admissible l) : radius l 1 = l 0 := by
  have zero : arc l 0 = 0 := by simp [arc]
  have first : arc l 1 = l 0 := by
    rw [arc_step l (k := 0) (by omega),zero,zero_add]
    rfl
  rw [radius,first,min_eq_left]
  linarith only [(hl 0).2]

theorem radius_last (hl : Admissible l) : radius l (n+2) = l (Fin.last (n+2)) := by
  have all : arc l (n+3) = ∑ j, l j := by simp [arc]
  have last : arc l (n+3) = arc l (n+2) + l (Fin.last (n+2)) :=
    arc_step l (k := n+2) (by omega)
  rw [all] at last
  rw [radius,min_eq_right]
  · linarith only [last]
  linarith only [last,(hl (Fin.last (n+2))).2]

theorem radius_pos (hl : Admissible l) {k : ℕ} (lo : 1 ≤ k) (hi : k ≤ n+2) :
    0 < radius l k := by
  rw [radius,lt_min_iff]
  constructor
  · exact Finset.sum_pos (fun i _ => (hl i).1)
      ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,lo⟩⟩
  have split := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j : Fin (n+3) => j.val < k) l
  unfold arc
  rw [← split,add_sub_cancel_left]
  exact Finset.sum_pos (fun i _ => (hl i).1) ⟨Fin.last (n+2),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,not_lt_of_ge hi⟩⟩

private theorem triangle_of_arcs {a b e : ℝ}
    (left : 0 < a) (right : a+e < b) (pos : 0 < e) (side : 2*e ≤ b) :
    e ≤ min a (b-a) + min (a+e) (b-(a+e)) ∧
    min a (b-a) ≤ min (a+e) (b-(a+e)) + e ∧
    min (a+e) (b-(a+e)) ≤ min a (b-a) + e := by
  simp only [min_def]
  split_ifs <;> refine ⟨?_,?_,?_⟩ <;> linarith

theorem radius_triangle (hl : Admissible l) {k : ℕ} (lo : 1 ≤ k) (hi : k ≤ n+1) :
    let e := l ⟨k,by omega⟩
    e ≤ radius l k + radius l (k+1) ∧
    radius l k ≤ radius l (k+1) + e ∧ radius l (k+1) ≤ radius l k + e := by
  have a := (lt_min_iff.mp (radius_pos hl lo (by omega))).1
  have b := (lt_min_iff.mp (radius_pos hl (k := k+1) (by omega) (by omega))).2
  have step := arc_step l (k := k) (by omega)
  rw [step] at b
  simp only [radius,step]
  exact triangle_of_arcs a (sub_pos.mp b) (hl ⟨k,by omega⟩).1 (hl ⟨k,by omega⟩).2

theorem radius_cont (n k : ℕ) : Continuous (fun l : Fin (n+3) → ℝ => radius l k) := by
  unfold radius arc
  fun_prop

assert_kernel_only radius_one
assert_kernel_only radius_last
assert_kernel_only radius_pos
assert_kernel_only radius_triangle
assert_kernel_only radius_cont

end TetraStereo.Combinatorics.Universal.Flip.Cone
