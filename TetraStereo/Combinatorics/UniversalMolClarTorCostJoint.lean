import TetraStereo.Combinatorics.UniversalMolClarTorCostMatrix

/-! # Two ordinary ranks and two measurement resources

A simultaneous cutoff for all mixtures, for arbitrary bounded
complex rank, and for real densities. The lower example already
works when the competing state obeys the target restrictions.
-/
namespace TetraStereo.Clar.TorCost
open Finset Inertia Letter Quantum Torus
open scoped Classical ComplexConjugate
noncomputable section

open Spectral (density reMatrix IsReal density_eq_iff)
open Ranks
variable {h r s m f : ℕ}

theorem clipped (h r s : ℕ) : order h (min r s) s = order h r s := by
  rcases le_total r s with a|a
  · rw [min_eq_left a]
  rw [min_eq_right a]
  have d : ordinary s ≤ ordinary r := Nat.add_le_add_left (Nat.log_mono_right a) _
  have q := aligned_le h s
  unfold order depth
  omega

theorem strict_joint {P : Op h → Prop} (hr : 1 ≤ r) (hs : r ≤ s)
    (toClass : ∀ {i} (A : Ens (Label h) i), P (density (Torus.prepare A)) → Budget A r s)
    (ofWitness : ∀ {i} (A : Ens (Label h) i), Budget A r s → (r = s → RealBudget A r) →
      P (density (Torus.prepare A))) :
    CodeStrict (joint h m f) P ↔ order h r s ≤ m ∧ 2*h ≤ f := by
  constructor
  · intro q
    by_contra! l
    obtain ⟨i,A,B,p,_,g,a,b,n,d⟩ := joint_lower hr hs (by omega : m < order h r s ∨ f < 2*h)
    have e := q _ _ ((state_prepared A).mpr a) ((state_prepared B).mpr b)
      (prepared A) (prepared B) (ofWitness A p (fun t => (g t).1)) (joint_iff.mpr d)
    exact n (prepare_faithful.mp (density_eq_iff.mp e))
  rintro ⟨u,v⟩ M N _ _ a b p e
  obtain ⟨i,A,rfl⟩ := a.factor
  obtain ⟨n,B,rfl⟩ := b.factor
  apply density_eq_iff.mpr
  refine upper_in_code (toClass A p) u (marginal_iff.mpr ?_)
  exact fun w l => read_eq.mp (recover (joint_iff.mp e) w (any w) l ((total_flips_le w).trans v))

theorem joint_ranks (hr : 1 ≤ r) (hs : 1 ≤ s) :
    CodeStrict (joint h m f) (fun M => M.rank ≤ r ∧ (reMatrix M).rank ≤ s) ↔
      order h r s ≤ m ∧ 2*h ≤ f := by
  rw [← clipped]
  apply strict_joint (le_min hr hs) (min_le_right r s)
  · intro i A p
    rw [rank_prepared,real_rank_prepared] at p
    exact (Spectral.budget_iff A _ _).mpr
      ⟨le_min p.1 ((Spectral.rank_realPart_lower (Spectral.density_pos A)).trans p.2),p.2⟩
  · intro i A p _
    rw [rank_prepared,real_rank_prepared]
    have g := (Spectral.budget_iff A _ _).mp p
    exact ⟨g.1.trans (min_le_left _ _),g.2⟩

theorem joint_real (hr : 1 ≤ r) :
    CodeStrict (joint h m f) (fun M => M.rank ≤ r ∧ IsReal M) ↔
      3*h + min h (aligned h r) ≤ m ∧ 2*h ≤ f := by
  rw [← order_real]
  apply strict_joint hr le_rfl
  · intro i A p
    rw [rank_prepared,real_prepared] at p
    exact ((Spectral.real_budget_iff _ _).mpr p).both
  · intro i A _ p
    rw [rank_prepared,real_prepared]
    exact (Spectral.real_budget_iff _ _).mp (p rfl)

theorem joint_complex (hr : 1 ≤ r) :
    CodeStrict (joint h m f) (fun M => M.rank ≤ r) ↔
      3*h + min h (1+Nat.log 2 r) ≤ m ∧ 2*h ≤ f := by
  rw [← show order h r (2*r) = 3*h + min h (1+Nat.log 2 r) from order_complex h hr]
  apply strict_joint hr (show r ≤ 2*r by omega)
  · intro i A p
    rw [rank_prepared] at p
    exact Budget.auto ((Spectral.rank_iff _ _).mpr p)
  · intro i A p _
    rw [rank_prepared]
    exact (Spectral.rank_iff _ _).mp p.1

theorem joint_mixed :
    CodeStrict (joint h m f) (fun _ => True) ↔ 4*h ≤ m ∧ 2*h ≤ f := by
  have e := joint_complex (h := h) (m := m) (f := f) (show 1 ≤ 2^h from Nat.succ_le_iff.mpr (by positivity))
  rw [Nat.log_pow (by decide),min_eq_left (by omega : h ≤ 1+h),
    show 3*h+h = 4*h by omega] at e
  refine Iff.trans ?_ e
  constructor
  · intro q M N a b u v _
    exact q M N a b u v trivial
  intro q M N a b u v _
  apply q M N a b u v
  obtain ⟨i,A,rfl⟩ := u.factor
  rw [rank_prepared,← label_count]
  exact Matrix.rank_le_card_width _

assert_kernel_only joint_ranks
assert_kernel_only joint_real
assert_kernel_only joint_complex
assert_kernel_only joint_mixed
end
end TetraStereo.Clar.TorCost
