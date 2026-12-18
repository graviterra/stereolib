import TetraStereo.Combinatorics.UniversalMolClarTorCostWidth

/-! # Strict tomography at the two-budget marginal order

The hidden letter for the inertia argument is X. The involution
defining the real part still detects Y. On the parity boundary
the next price layer vanishes identically on both real parts.
The shared Gram bound then restores the remaining complex entries.
-/
namespace TetraStereo.Clar.TorCost
open Finset Inertia Letter Quantum Torus
open scoped Classical ComplexConjugate
noncomputable section

open Ranks
variable {h r s i n m : ℕ} {T U : Table (Fin h)}

theorem turned_midpoint (T : Table (Fin h)) (a t x y) :
    kernel (turn (evenTable T)) a t x y + kernel (turn (evenTable T)) a t x y =
      kernel (turn T) a t x y + kernel (turn (reflect T)) a t x y := by
  rw [← kernel_add,← turn_add,Ranks.even_sum,turn_add,kernel_add]

theorem shared (dt : RankBound T i) (du : RankBound U n)
    (b : RankBound (evenTable T) s) (eq : evenTable T = evenTable U)
    (e : ∀ w, (yset w).card ≤ m → turn T w = turn U w) (small : s < 2^(m+1)) :
    T = U := by
  apply turn_injective
  by_contra ne
  have missed (w) (p : (turn T - turn U) w ≠ 0) : m+1 ≤ (yset w).card :=
    by_contra fun n => p (sub_eq_zero.mpr (e w (by omega)))
  obtain ⟨a,t,H,fh,f,le,off,diag⟩ := full_block (sub_ne_zero.mpr ne) missed
  obtain ⟨u,hu⟩ := turn_rank b a t
  obtain ⟨v,hv⟩ := turn_rank dt a t
  obtain ⟨v',hv'⟩ := turn_rank (reflect_rank dt) a t
  obtain ⟨w,hw⟩ := turn_rank du a t
  obtain ⟨w',hw'⟩ := turn_rank (reflect_rank du) a t
  apply small.not_ge
  refine le.trans (common_bound (u ∘ f) (v ∘ f) (v' ∘ f) (w ∘ f) (w' ∘ f) ?_ ?_ ?_ ?_)
  · intro x y
    have q := turned_midpoint T a t (f x) (f y)
    rw [hu,hv,hv'] at q
    exact q
  · intro x y
    have q := turned_midpoint U a t (f x) (f y)
    rw [← eq,hu,hw,hw'] at q
    exact q
  · intro x y k
    have q := off x y k
    rw [kernel_sub,hv,hw] at q
    exact q
  · intro x
    have q := diag x
    rw [kernel_sub,hv,hw] at q
    exact q

theorem real_layer (bound : RankBound (evenTable T) s) (du : RankBound U n)
    (e : ∀ w, totalSpins w ≤ 3*h+m → T w = U w)
    (p : Even (h+m)) (small : s < 2^(m+1)) : evenTable T = evenTable U := by
  apply turn_injective
  apply strict (turn_rank bound) (turn_rank (even_rank du)) _ small
  intro w f
  rw [turn,turn,evenTable,evenTable]
  split
  next g =>
    have l := swapped_cost w
    have u := (spin_parity _).mpr g
    rw [Nat.even_iff] at p u
    rw [e _ (by omega)]
  · rfl

theorem upper (lim : Limits T r s) (du : RankBound U n)
    (e : ∀ w, totalSpins w ≤ order h r s → T w = U w) : T = U := by
  obtain ⟨⟨i,a,dt⟩,⟨j,b,bound⟩⟩ := lim
  unfold order at e
  have g : ∀ w, (yset w).card ≤ depth h r s → turn T w = turn U w := by
    intro w l
    rw [turn,turn,e _ ((swapped_cost w).trans (by omega))]
  rcases order_cases h r s with high|small|⟨p,tiny⟩
  · exact funext fun w => e w ((total_spins_le w).trans (by omega))
  · exact turn_injective (strict (turn_rank dt) (turn_rank du) g (a.trans_lt small))
  exact shared dt du bound (real_layer bound du e p (b.trans_lt tiny)) g (b.trans_lt tiny)

theorem upper_in_code {A : Ens (Label h) i} {B : Ens (Label h) n} (lim : Budget A r s)
    (ht : order h r s ≤ m) (e : UpTo m (Torus.prepare A) (Torus.prepare B)) :
    gram (Torus.prepare A) = gram (Torus.prepare B) :=
  prepare_faithful.mpr (tomography.mp (upper ((table_limits _).mpr lim) (ensemble_rank B)
    (fun w l => marginal_iff.mp e w (l.trans ht))))

assert_kernel_only shared
assert_kernel_only real_layer
assert_kernel_only upper
assert_kernel_only upper_in_code
end
end TetraStereo.Clar.TorCost
