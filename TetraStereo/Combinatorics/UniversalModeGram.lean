import TetraStereo.KernelOnly
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Ring

/-! # Fixed-order Gram elimination

A pivot tests both orientations of its entire row. When it is zero,
all entries in that row and column must vanish. In this branch the
Schur update leaves the trailing block unchanged by total division.
A successful rational elimination realizes the matrix in at most n
real dimensions. Necessity allows any real inner product space.
-/

namespace TetraStereo.Combinatorics.Universal.Mode

open scoped InnerProductSpace

abbrev QGram (n : ℕ) := Fin n → Fin n → ℚ

variable {n : ℕ}

def gramPivot (G : QGram (n+1)) (j : Fin (n+1)) : Bool :=
  decide (G j 0 = G 0 j) && (decide (0 < G 0 0) || decide (G 0 j = 0))

def gramTail (G : QGram (n+1)) : QGram n := fun i j =>
  G i.succ j.succ - G i.succ 0 * G 0 j.succ / G 0 0

def gramValid : {m : ℕ} → QGram m → Bool
  | 0,_ => true
  | m+1,G => (List.finRange (m+1)).all (gramPivot G) && gramValid (gramTail G)

theorem gramValid_succ (G : QGram (n+1)) :
    gramValid G = true ↔
      (∀ j, G j 0 = G 0 j ∧ (0 < G 0 0 ∨ G 0 j = 0)) ∧ gramValid (gramTail G) = true := by
  simp [gramValid,gramPivot,List.all_eq_true]

theorem gramValid_of_inner (G : QGram n) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : Fin n → E) (hx : ∀ i j, ⟪x i,x j⟫_ℝ = (G i j : ℝ)) :
    gramValid G = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [gramValid_succ]
    have test (j : Fin (n+1)) : G j 0 = G 0 j ∧ (0 < G 0 0 ∨ G 0 j = 0) := by
      constructor
      · exact_mod_cast ((hx j 0).symm.trans ((real_inner_comm _ _).trans (hx 0 j)))
      by_cases h : x 0 = 0
      · right
        have eq := hx 0 j
        rw [h,inner_zero_left] at eq
        exact_mod_cast eq.symm
      left
      have pos : (0 : ℝ) < G 0 0 := by
        rw [← hx,real_inner_self_eq_norm_sq]
        exact sq_pos_of_pos (norm_pos_iff.mpr h)
      exact_mod_cast pos
    let c (j : Fin n) := (G 0 j.succ : ℝ) / G 0 0
    have orth (j : Fin n) : ⟪x 0,x j.succ - c j • x 0⟫_ℝ = 0 := by
      rw [inner_sub_right,real_inner_smul_right,hx,hx]
      unfold c
      rcases (test j.succ).2 with pos | z
      · rw [div_mul_cancel₀ _ (show (G 0 0 : ℝ) ≠ 0 by exact_mod_cast pos.ne'),sub_self]
      simp [z]
    refine ⟨test,ih _ (fun i => x i.succ - c i • x 0) ?_⟩
    intro i j
    rw [inner_sub_left,real_inner_smul_left,orth,mul_zero,sub_zero,inner_sub_right,
      real_inner_smul_right,hx,hx]
    simp only [c,gramTail,Rat.cast_sub,Rat.cast_div,Rat.cast_mul]
    ring

private noncomputable def gramPrepend (u : ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n+1)) :=
  WithLp.toLp 2 (Fin.cons (α := fun _ : Fin (n+1) => ℝ) u (fun i => p i))

private theorem gramPrepend_inner (u v : ℝ) (p q : EuclideanSpace ℝ (Fin n)) :
    ⟪gramPrepend u p,gramPrepend v q⟫_ℝ = u*v + ⟪p,q⟫_ℝ := by
  simp [gramPrepend,PiLp.inner_apply,Fin.sum_univ_succ,mul_comm]

theorem gramValid_iff (G : QGram n) :
    gramValid G = true ↔ ∃ x : Fin n → EuclideanSpace ℝ (Fin n),
      ∀ i j, ⟪x i,x j⟫_ℝ = (G i j : ℝ) := by
  refine ⟨?_,fun ⟨x,hx⟩ => gramValid_of_inner G x hx⟩
  intro h
  induction n with
  | zero => exact ⟨fun _ => 0,fun i => Fin.elim0 i⟩
  | succ n ih =>
    rw [gramValid_succ] at h
    obtain ⟨p,hp⟩ := ih _ h.2
    have hn : (0 : ℝ) ≤ G 0 0 := by
      exact_mod_cast ((h.1 0).2.elim le_of_lt (fun e => e.ge))
    let u (i : Fin (n+1)) := (G i 0 : ℝ) / Real.sqrt (G 0 0)
    let v : Fin (n+1) → EuclideanSpace ℝ (Fin n) :=
      Fin.cons (α := fun _ => EuclideanSpace ℝ (Fin n)) 0 p
    have prod (i j : Fin (n+1)) : u i*u j = (G i 0 : ℝ)*G 0 j/G 0 0 := by
      unfold u
      rw [div_mul_div_comm,← sq,Real.sq_sqrt hn,(h.1 j).1]
    have top (j : Fin (n+1)) : (G 0 0 : ℝ)*G 0 j/G 0 0 = G 0 j := by
      rcases (h.1 j).2 with pos | z
      · exact mul_div_cancel_left₀ _ (show (G 0 0 : ℝ) ≠ 0 by exact_mod_cast pos.ne')
      simp [z]
    refine ⟨fun i => gramPrepend (u i) (v i),?_⟩
    intro i j
    rw [gramPrepend_inner,prod]
    cases i using Fin.cases with
    | zero => simp [v,top]
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        rw [(h.1 i.succ).1,mul_comm,top]
        simp [v]
      | succ j => simp [v,hp,gramTail]

assert_kernel_only gramValid_succ
assert_kernel_only gramValid_of_inner
assert_kernel_only gramValid_iff
end TetraStereo.Combinatorics.Universal.Mode
