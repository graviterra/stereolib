import TetraStereo.Combinatorics.UniversalDiamondLocal
import TetraStereo.Combinatorics.UniversalNoCoverCaps

/-!
# The next admissible simple diamond polygon above six has length fourteen

The lower bound applies to every alternating walk in the diamond frame
that realizes the labelled cycle and has a full hydrogen completion. It
uses only the necessary carbon and hydrogen contacts. The positive
witness at fourteen uses all the contact and embedding checks.
This is a statement about this lattice family only.
-/

namespace TetraStereo.Combinatorics.Universal.Diamond

open HexagonCage HexagonStrip NoCover

variable {n : ℕ} [NeZero n] {p : Fin n → V} {f : Axes} {w : Fin n → Fin 4}
  {hands : List (Hand (Fin n))} {H : V → V → Prop}

theorem Walk.even (h : Walk f p w) : n % 2 = 0 := by
  by_contra he
  have e₀ : node n n = node n 0 := by apply Fin.ext; simp [node]
  have e₁ : node n (n+1) = node n 1 := by apply Fin.ext; simp [node]
  have hh := h n
  rw [e₁,e₀,h 0,label,label,e₀] at hh
  rw [show facing n = !facing 0 by simp [facing,he],opposite] at hh
  have hz : vec f (facing 0) (w (node n 0)) = 0 := by
    linear_combination (norm := module) (1/2:ℝ) • hh
  have hu := unit f (facing 0) (w (node n 0))
  rw [hz,norm_zero] at hu
  norm_num at hu

private theorem at_origin {x : Grid} (he : f.act (asP x) = 0) : x = (0,0,0) := by
  have h := f.injective (he.trans f.act_zero.symm)
  obtain ⟨a,b,c⟩ := x
  simpa [asP] using h

/-- Start at label 1 to expose the predecessor of each vertex. The
search uses the original letters, without normalizing any direction. -/
theorem Walk.accepted (h : Walk f p w) (hn : 8 ≤ n) (m : Model bond hands p)
    (c : Completion bond p H) : search n (0,0,0) false [] = true := by
  let a := fun k => label w (k+1)
  have hs := shape_of_eight hn
  have ok (k : ℕ) : legal (history a k) (a k) = true :=
    history_legal a (fun j => h.adjacent hs m (j+1)) (h.three_apart hs m c) k
  have run (r k : ℕ) (x : Grid) (endAt : k+r = n)
      (hx : f.act (asP x) = p (node n (k+1)) - p (node n 1)) :
      Closes r x (facing (k+1)) (history a k) := by
    induction r generalizing k x with
    | zero =>
      have e : node n (k+1) = node n 1 := by
        rw [show k = n by omega]
        apply Fin.ext
        simp [node]
      rw [e,sub_self] at hx
      rw [at_origin hx]
      exact .done _ _
    | succ r ih =>
      refine .step (ok k) ?_
      rw [← flip]
      apply ih (k+1) _ (by omega)
      rw [asP_advance,f.act_add,hx]
      change _ + vec f (facing (k+1)) (label w (k+1)) = _
      rw [← h (k+1)]
      abel
  apply Closes.accepted
  exact run n 0 _ (by omega) (by simp [asP]; exact f.act_zero)

/-- A single spatial statement excludes all three even lengths and,
by alternation, all intervening odd lengths. -/
theorem Walk.length_gap (h : Walk f p w) (hn : 6 < n) (m : Model bond hands p)
    (c : Completion bond p H) : 14 ≤ n := by
  have parity := h.even
  have yes := h.accepted (by omega) m c
  by_contra bad
  have cases' : n = 8 ∨ n = 10 ∨ n = 12 := by omega
  have no : search n (0,0,0) false [] = false := by
    rcases cases' with e|e|e
    · rw [e]; exact rejected.1
    · rw [e]; exact rejected.2.1
    rw [e]; exact rejected.2.2
  rw [no] at yes
  contradiction

def letters14 : Fin 14 → Fin 4 := ![0,1,0,1,2,3,2,0,1,0,1,2,3,2]

theorem diamond14 (f : Axes) (o : V) : Walk f (pose f o ring14) letters14 := by
  have table : ∀ i : Fin 14, ring14 (node 14 (i.val+1)) - ring14 i =
      asP (ray (facing i.val) (letters14 i)) := by decide +kernel
  intro k
  have same : facing (node 14 k).val = facing k := by
    unfold facing node
    have e : (k%14)%2 = k%2 := by omega
    simp only [e]
  have h := table (node 14 k)
  rw [show node 14 ((node 14 k).val+1) = node 14 (k+1) by
    apply Fin.ext; exact Nat.mod_add_mod _ _ _,same] at h
  rw [pose_sub,h]
  rfl

def Admissible (n : ℕ) [NeZero n] : Prop :=
  ∃ (p : Fin n → V) (f : Axes) (w : Fin n → Fin 4) (H : V → V → Prop),
    Walk f p w ∧ Model bond [] p ∧ Completion bond p H

theorem fourteen : Admissible 14 := by
  obtain ⟨f,o,m,H,c⟩ := ring14_completion
  exact ⟨_,f,letters14,H,diamond14 f o,m,c⟩

theorem next_after_six : Admissible 14 ∧
    ∀ n : ℕ, ∀ [NeZero n], 6 < n → Admissible n → 14 ≤ n := by
  refine ⟨fourteen,?_⟩
  rintro n _ hn ⟨p,f,w,H,h,m,c⟩
  exact h.length_gap hn m c

assert_kernel_only Walk.even
assert_kernel_only Walk.accepted
assert_kernel_only Walk.length_gap
assert_kernel_only diamond14
assert_kernel_only next_after_six

end TetraStereo.Combinatorics.Universal.Diamond
