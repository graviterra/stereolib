import TetraStereo.Combinatorics.UniversalMolClarTorCostMarkers

/-! # Sharp real-product threshold in the uniform pure fibre

Real product information is recovered at exactly four physical
spins and two off-axis spins per logical site. This is joint:
both lower bounds hold for the same pair of flat pure states.
-/
namespace TetraStereo.Clar.TorCost
open Finset Inertia Letter Quantum Torus
open scoped Classical ComplexConjugate
noncomputable section

variable {h s f t : ℕ}

theorem real_cost {w : Quantum.Word (Fin h)} (g : RealWord w)
    (l : totalSpins w < 4*h) : totalFlips w < 2*h := by
  by_contra! a
  by_cases p : ∃ j, w j = one ∨ w j = Z
  · obtain ⟨j,n⟩ := p
    have q : totalFlips w < ∑ _ : Fin h, 2 := by
      apply sum_lt_sum
      · intro k _
        cases w k <;> decide
      · refine ⟨j,mem_univ _,?_⟩
        rcases n with e|e <;> rw [e] <;> decide
    simp at q
    omega
  push Not at p
  have e (j) : w j = X := by
    have v := g j
    have u := p j
    cases m : w j <;> simp_all
  simp [totalSpins,e,mul_comm,spins] at l

theorem marked_diff (p : 0 < h) :
    ¬ RealProducts (Torus.prepare (vector (marked h false))) (Torus.prepare (vector (marked h true))) := by
  intro u
  let w : Quantum.Word (Fin h) := fun _ => X
  have g : RealWord w := by simp [RealWord,w]
  have a := axis_iff.mp (products_iff.mp u) w (yes.mpr g) ((total_flips_le w).trans (by omega))
  have e := marked_read p g
  rw [read_eq.mpr a,sub_self] at e
  change 0 = (Complex.normSq (flat h (fun _ => false)) : ℂ) * _ at e
  unfold w at e
  rw [ghz_signal] at e
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (mt Complex.normSq_eq_zero.mp (flat_ne _)))
    (by norm_num) e.symm

theorem marked_agree (l : s < 4*h ∨ f < 2*h) :
    Observes true s f (Torus.prepare (vector (marked h false))) (Torus.prepare (vector (marked h true))) := by
  apply simulate
  intro w g a b
  have p := yes.mp g
  have d : totalFlips w < 2*h := l.elim (fun k => real_cost p (a.trans_lt k)) (b.trans_lt ·)
  apply sub_eq_zero.mp
  rw [marked_read (by omega) p,ghz_blind d,sub_self,mul_zero]

theorem marked_lower (l : t < 2*h) :
    ∃ v w : Label h → ℂ, let A := Torus.prepare (vector v)
      let B := Torus.prepare (vector w)
      Spectral.density A ∈ pureSet (flat h) ∧ Spectral.density B ∈ pureSet (flat h) ∧
      read A eye = 1 ∧ read B eye = 1 ∧ Settings true t A B ∧ ¬ RealProducts A B := by
  refine ⟨marked h false,marked h true,marked_pure _ _,marked_pure _ _,?_,?_,
    settings_iff.mpr ?_,marked_diff (by omega)⟩
  · rw [read_energy,prepare_energy,← read_energy,marked_unit]
  · rw [read_energy,prepare_energy,← read_energy,marked_unit]
  · exact fun w g b => marked_agree (Or.inr l) w g (all_spins w) b

theorem real_products_iff :
    (∀ (i n) (A : Ens (Label h) i) (B : Ens (Torus.State h) n),
      read (Torus.prepare A) eye = 1 → read B eye = 1 →
      Settings true t (Torus.prepare A) B → RealProducts (Torus.prepare A) B) ↔ 2*h ≤ t := by
  refine ⟨fun u => le_of_not_gt fun l => ?_,
    fun ht _ _ _ _ _ _ d => strict_real ht (x_iff.mpr (settings_iff.mp d))⟩
  obtain ⟨v,w,_,_,a,b,d,n⟩ := marked_lower l
  exact n (u _ _ _ _ a b d)

theorem joint_real_iff :
    (∀ (i n) (A : Ens (Label h) i) (B : Ens (Label h) n),
      read A eye = 1 → read B eye = 1 →
      Observes true s f (Torus.prepare A) (Torus.prepare B) →
      RealProducts (Torus.prepare A) (Torus.prepare B)) ↔ 4*h ≤ s ∧ 2*h ≤ f := by
  constructor
  · intro u
    by_contra! l
    have p : s < 4*h ∨ f < 2*h := by omega
    exact marked_diff (by omega) (u _ _ _ _ (marked_unit _ _) (marked_unit _ _) (marked_agree p))
  · rintro ⟨a,b⟩ _ _ _ _ _ _ d
    apply products_iff.mpr
    apply axis_iff.mpr
    exact fun w g _ => read_eq.mp (recover d w g ((total_spins_le w).trans a) ((total_flips_le w).trans b))

assert_kernel_only marked_lower
assert_kernel_only real_products_iff
assert_kernel_only joint_real_iff
end
end TetraStereo.Clar.TorCost
