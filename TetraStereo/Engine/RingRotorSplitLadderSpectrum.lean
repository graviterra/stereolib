import TetraStereo.Engine.RingRotorSplitLadderSolve
import TetraStereo.Engine.RingRotorSplitProfileNewBlockClock

/-! # Realization of an entire finite precision curve by a single spectrum
The orthogonal change of coordinates is fixed before varying the amplitude.
The recursion also works for positive, nonconstant damping. -/
set_option autoImplicit false
noncomputable section
open Real Matrix
open scoped RealInnerProductSpace
namespace TetraStereo.Engine.RingSaddle.Spectral.Ladder
variable {n : ℕ}

open Inverse Profile.Block

theorem finite_realization (S : ℕ → Pair) (i n : ℕ) :
    ∃ q u : Fin n → ℝ, (∀ j, 0 < q j) ∧ ∀ e > 0, value q u e = window S i n e := by
  induction n generalizing i with
  | zero =>
    exact ⟨0,0,fun j => Fin.elim0 j,fun e _ => by simp [value,window]⟩
  | succ n ih =>
    obtain ⟨q,u,hq,hu⟩ := ih (i+1)
    have h := positive (u := u) hq
    refine ⟨h.1.eigenvalues,fun j => h.1.eigenvectorBasis j ⬝ᵥ
      derivative (S i).v (S i).u u,h.eigenvalues_pos,?_⟩
    intro e he
    rw [resolvent h he (solve_eq hq he (S i).v (S i).u u),information,hu e he,window]
    rfl

theorem spectrum {a : ℝ} (ha : 0 < a) (S : ℕ → ℝ) (hn : 0 < n) :
    ∃ E : Experiment (Fin n), ∀ x, E.info x = tail ha S 0 (some n) (exp (-2*x)) := by
  obtain ⟨q,u,hq,hu⟩ := finite_realization (clock ha S) 0 n
  have hm (e : ℝ) (he : 0 < e) : value q u e = tail ha S 0 (some n) e := by
    simpa only [tail,Nat.sub_zero] using hu e he
  have hv : ∃ i, u i ≠ 0 := by
    by_contra! h
    have hc : covers 1 (some n) := by rintro m hm; cases hm; exact hn
    have hh := (regular ha S hc).2.positive _ one_pos
    rw [← hm _ one_pos] at hh
    simp [value,h] at hh
  exact ⟨⟨q,u,hq,hv⟩,fun x => hm _ (exp_pos _)⟩

assert_kernel_only spectrum
end TetraStereo.Engine.RingSaddle.Spectral.Ladder
