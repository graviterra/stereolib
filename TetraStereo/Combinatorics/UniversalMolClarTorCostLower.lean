import TetraStereo.Combinatorics.UniversalMolClarTorCostSeeds

/-! # Normalized lower bounds for both resources

Both endpoints fit the two budgets. They are both real whenever
the depth has the same parity as the patch count, in particular
for the optimal real mixed-state threshold.
-/
namespace TetraStereo.Clar.TorCost
open Finset Inertia Letter Quantum Torus
open scoped Classical ComplexConjugate
noncomputable section

open Ranks
variable {h r s d i : ℕ}

theorem matched (h r : ℕ) : Even (h+depth h r r) := by
  rw [depth,min_eq_right (aligned_le h r)]
  rcases le_total h (aligned h r) with a|a
  · rw [min_eq_left a]
    exact ⟨h,rfl⟩
  · rw [min_eq_right a]
    exact aligned_parity h r

theorem mismatch_positive (p : ¬Even (h+depth h r s)) : 1 ≤ depth h r s := by
  have a := aligned_parity h s
  have b : 1 ≤ ordinary r := by unfold ordinary;omega
  rw [Nat.even_iff] at p a
  unfold depth at *
  omega

theorem witness_budget {A : Ens (Label h) i} (hr : 1 ≤ r) (hs : r ≤ s)
    (size : i = 2^(depth h r s-1)) (fixed : Even (h+depth h r s) → reflect (table A) = table A) :
    Budget A r s ∧ (Even (h+depth h r s) → RealBudget A r) := by
  have a : i ≤ r := size.trans_le (rank_fits hr le_rfl)
  have g : Even (h+depth h r s) → RealBudget A r :=
    fun e => (table_real _).mp ⟨⟨_,a,ensemble_rank _⟩,fixed e⟩
  refine ⟨⟨rank_mono (rank_self _) a,?_⟩,g⟩
  by_cases p : Even (h+depth h r s)
  · exact rank_mono (g p).both.2 hs
  apply rank_mono (rank_self _)
  rw [size,← mul_two,← pow_succ,Nat.sub_add_cancel (mismatch_positive p)]
  exact real_fits (hr.trans hs) le_rfl p

theorem lower (hp : 1 ≤ h) (hr : 1 ≤ r) (hs : r ≤ s) :
    ∃ (i : ℕ) (A B : Ens (Label h) i),
      Budget A r s ∧ Budget B r s ∧
      (Even (h+depth h r s) → RealBudget A r ∧ RealBudget B r) ∧
      read A eye = 1 ∧ read B eye = 1 ∧ gram A ≠ gram B ∧
      ∀ w, below h (depth h r s) w → table A w = table B w := by
  obtain ⟨T,U,a,b,n,e,u,v⟩ := construction hp (depth_le h r s)
  obtain ⟨A,rfl⟩ := (Quantum.rank_iff _).mp a
  obtain ⟨B,rfl⟩ := (Quantum.rank_iff _).mp b
  have p := witness_budget hr hs (A := A) rfl fun k => u.trans (if_pos k)
  have q := witness_budget hr hs (A := B) rfl fun k => v.trans (if_pos k)
  have mass := read_eq.mpr (e (fun _ => one) (Or.inr (by simp [totalFlips,flips];omega)))
  rw [matrix_one] at mass
  obtain ⟨c,_,m,t,d⟩ := normalize_two A B mass (mt tomography.mpr n)
  refine ⟨_,_,_,p.1.scale c,q.1.scale c,fun k => ⟨(p.2 k).scale c,(q.2 k).scale c⟩,m,t,d,?_⟩
  intro w l
  apply read_eq.mp
  rw [read_scale,read_scale,read_eq.mpr (e w l)]

theorem joint_lower {m f : ℕ} (hr : 1 ≤ r) (hs : r ≤ s)
    (l : m < order h r s ∨ f < 2*h) :
    ∃ (i : ℕ) (A B : Ens (Label h) i),
      Budget A r s ∧ Budget B r s ∧ (r = s → RealBudget A r ∧ RealBudget B r) ∧
      read A eye = 1 ∧ read B eye = 1 ∧ gram A ≠ gram B ∧
      Observes false m f (Torus.prepare A) (Torus.prepare B) := by
  have hp : 1 ≤ h := by
    have := depth_le h r s
    unfold order at l
    omega
  obtain ⟨i,A,B,a,b,g,p,q,n,e⟩ := lower hp hr hs
  refine ⟨i,A,B,a,b,fun k => g (by rw [← k];exact matched _ _),p,q,n,simulate ?_⟩
  exact fun w _ v u => read_eq.mpr (e w (l.imp (v.trans_lt ·) (u.trans_lt ·)))

assert_kernel_only matched
assert_kernel_only lower
assert_kernel_only joint_lower
end
end TetraStereo.Clar.TorCost
