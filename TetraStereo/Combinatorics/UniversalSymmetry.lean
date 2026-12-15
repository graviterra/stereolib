import TetraStereo.Combinatorics.UniversalDiamond
import TetraStereo.Combinatorics.UniversalDiamondInversion
import TetraStereo.Combinatorics.UniversalOrbitLaw

/-!
# Symmetry in every admissible fourteen-member diamond polygon

Retain the actual letters of an arbitrary spatial walk. Its contact
constraints enforce all four comparisons across the history boundary.
A half-period of the letters has odd length, so opposite steps sum to
zero. The inversion centre is the common midpoint of all opposite pairs.
-/

namespace TetraStereo.Combinatorics.Universal.Diamond

open HexagonCage HexagonStrip NoCover

variable {n : ℕ} [NeZero n] {p : Fin n → V} {f : Axes} {w : Fin n → Fin 4}
  {hands : List (Hand (Fin n))} {H : V → V → Prop}

private theorem trace_at_origin {x : Grid} (he : f.act (asP x) = 0) : x = (0,0,0) := by
  have h := f.injective (he.trans f.act_zero.symm)
  obtain ⟨a,b,c⟩ := x
  simpa [asP] using h

/-- Start at label 1 to expose the predecessor of each vertex. The
search uses the original letters, without normalizing any direction. -/
theorem Walk.trace (h : Walk f p w) (hn : 8 ≤ n) (m : Model bond hands p)
    (c : Completion bond p H) :
    Trace (history (fun k => label w (k+1)) n) n (0,0,0) false [] := by
  let a := fun k => label w (k+1)
  have hs := shape_of_eight hn
  have ok (k : ℕ) : legal (history a k) (a k) = true :=
    history_legal a (fun j => h.adjacent hs m (j+1)) (h.three_apart hs m c) k
  have run (r k : ℕ) (x : Grid) (endAt : k+r = n)
      (hx : f.act (asP x) = p (node n (k+1)) - p (node n 1)) :
      Trace (history a n) r x (facing (k+1)) (history a k) := by
    induction r generalizing k x with
    | zero =>
      have e : node n (k+1) = node n 1 := by
        rw [show k = n by omega]
        apply Fin.ext
        simp [node]
      rw [e,sub_self] at hx
      rw [trace_at_origin hx,show k = n by omega]
      exact .done _
    | succ r ih =>
      refine .step (ok k) ?_
      rw [← flip]
      apply ih (k+1) _ (by omega)
      rw [asP_advance,f.act_add,hx]
      change _ + vec f (facing (k+1)) (label w (k+1)) = _
      rw [← h (k+1)]
      abel
  exact run n 0 _ (by omega) (by simp [asP]; exact f.act_zero)


section

variable {p : Fin 14 → V} {w : Fin 14 → Fin 4} {hands : List (Hand (Fin 14))}

theorem Walk.cyclic (h : Walk f p w) (m : Model bond hands p) (c : Completion bond p H) :
    let a := fun k => label w (k+1)
    pattern (history a 14) = true ∧ ∀ j : Fin 7, a (j.val+7) = a j.val := by
  have shape : Shape 14 := shape_of_eight (by decide)
  have t := h.trace (by decide) m c
  have adj := h.adjacent shape m 14
  have e := h.three_apart shape m c
  exact ⟨(classify _ t adj (e 11) (e 12) (e 13)).2,
    period_seven _ t adj (e 11) (e 12) (e 13)⟩

theorem Walk.periodic (h : Walk f p w) (m : Model bond hands p) (c : Completion bond p H)
    (k : ℕ) : label w (k+7) = label w k := by
  have per := (h.cyclic m c).2
  have table (i : Fin 14) : label w (i.val+7) = w i := by
    fin_cases i
    · exact (per 6).symm
    · exact per 0
    · exact per 1
    · exact per 2
    · exact per 3
    · exact per 4
    · exact per 5
    · exact per 6
    · exact (per 0).symm
    · exact (per 1).symm
    · exact (per 2).symm
    · exact (per 3).symm
    · exact (per 4).symm
    · exact (per 5).symm
  have e := table (node 14 k)
  unfold label at *
  rw [show node 14 ((node 14 k).val+7) = node 14 (k+7) by
    apply Fin.ext; exact Nat.mod_add_mod _ _ _] at e
  exact e

theorem Walk.antipodal (h : Walk f p w) (m : Model bond hands p) (c : Completion bond p H)
    (k : ℕ) : p (node 14 (k+7)) + p (node 14 k) = p (node 14 7) + p (node 14 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e := h (k+7)
    rw [h.periodic m c,show facing (k+7) = !facing k by
      rw [show facing (k+7) = !(facing (k+6)) from flip _]
      congr 1; unfold facing; congr 2; omega,opposite] at e
    rw [show k+1+7 = k+7+1 by omega]
    linear_combination (norm := module) e + (h k) + ih

theorem Walk.central (h : Walk f p w) (m : Model bond hands p) (c : Completion bond p H) :
    ∃ o : V, ∀ k : ℕ, p (node 14 (k+7)) = (2:ℝ) • o - p (node 14 k) := by
  refine ⟨(1/2:ℝ) • (p (node 14 7) + p (node 14 0)),fun k => ?_⟩
  linear_combination (norm := module) h.antipodal m c k

theorem Walk.two_rays (h : Walk f p w) (m : Model bond hands p) : TwoRays p := by
  intro i
  let k := i.val+13
  have e : node 14 (k+1) = i := by
    apply Fin.ext
    change (i.val+13+1)%14 = i.val
    omega
  refine ⟨node 14 k,node 14 (k+2),?_,?_,?_⟩
  · exact fun he => (shape_of_eight (n := 14) (by decide) |>.shift k).1 (m.inj he)
  · rw [norm_sub_rev,← e,h k,unit]
  rw [← e,h (k+1),unit]

/-- Inversion preserves the entire completed structure, including the
attachment relation between every hydrogen and its parent carbon. -/
theorem Walk.completed_symmetry (h : Walk f p w) (m : Model bond hands p)
    (c : Completion bond p H) :
    ∃ o : V, (∀ k : ℕ, p (node 14 (k+7)) = (2:ℝ) • o - p (node 14 k)) ∧
      ∀ u x, H u x ↔ H ((2:ℝ) • o - u) ((2:ℝ) • o - x) := by
  obtain ⟨o,e⟩ := h.central m c
  refine ⟨o,e,(h.two_rays m).inversion c _ ?_⟩
  intro i
  refine ⟨node 14 (i.val+7),?_⟩
  rw [e,show node 14 i.val = i by apply Fin.ext; exact Nat.mod_eq_of_lt i.isLt]

end

assert_kernel_only Walk.trace
assert_kernel_only Walk.cyclic
assert_kernel_only Walk.periodic
assert_kernel_only Walk.antipodal
assert_kernel_only Walk.central
assert_kernel_only Walk.two_rays
assert_kernel_only Walk.completed_symmetry

end TetraStereo.Combinatorics.Universal.Diamond
