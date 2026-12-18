import TetraStereo.Combinatorics.UniversalMolClarSpectralCriterion

/-! # Sharp logical tests on ordinary density matrices

Each set of words is interpreted as a family of Pauli matrices,
with equality of the full complex traces. The two rank bounds
refer respectively to the complex density and to its entrywise
real part as a matrix over the reals.
-/
namespace TetraStereo.Clar.Quantum.Spectral
open Finset Inertia Letter Matrix
open scoped Classical ComplexConjugate ComplexOrder Matrix
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J] {k r s t : ℕ}

def paulis (p : Word J → Prop) (O : Operator J) :=
  ∃ w, p w ∧ O = Matrix.of (matrix w)

theorem measures_paulis (p : Word J → Prop) (M N : Operator J)
    (h : M.IsHermitian) (g : N.IsHermitian) :
    Measures (paulis p) M N ↔ ∀ w, p w → mom M w = mom N w := by
  constructor
  · intro e w a
    exact congrArg Complex.re (e _ ⟨w,a,rfl⟩)
  rintro e _ ⟨w,a,rfl⟩
  rw [← trace_mom h,← trace_mom g,e _ a]

theorem logical_iff {P : Operator J → Prop} {Q : ∀ {i}, Ens (Spin J) i → Prop}
    (p : Word J → Prop) (e : ∀ {i} (A : Ens (Spin J) i), P (density A) ↔ Q A) :
    Complete (paulis p) P ↔ Ranks.Logical p Q := by
  refine determines_iff e ?_
  intro i j A B
  rw [measures_paulis _ _ _ (density_pos A).isHermitian (density_pos B).isHermitian,
    mom_density,mom_density]

theorem two_budget_cost (hk : 1 ≤ k) (hr : 1 ≤ r) (hs : 1 ≤ s) (t : ℕ) :
    Complete (paulis (fun w : Word (Fin k) => cost w ≤ t))
      (fun M => M.rank ≤ r ∧ (reMatrix M).rank ≤ s) ↔
      2*k + min k (min (1 + Nat.log 2 r) (2 * ((1 + Nat.log 2 s) / 2))) ≤ t :=
  (logical_iff _ (fun A => (budget_iff A r s).symm)).trans (Ranks.two_budget_cost hk hr hs t)

theorem real_cost (hk : 1 ≤ k) (hr : 1 ≤ r) (t : ℕ) :
    Complete (paulis (fun w : Word (Fin k) => cost w ≤ t))
      (fun M => M.rank ≤ r ∧ IsReal M) ↔
      2*k + min k (2 * ((1 + Nat.log 2 r) / 2)) ≤ t :=
  (logical_iff _ (fun A => (real_budget_iff A r).symm)).trans (Ranks.exact_real_cost hk hr t)

theorem complex_cost (hk : 1 ≤ k) (hr : 1 ≤ r) (t : ℕ) :
    Complete (paulis (fun w : Word (Fin k) => cost w ≤ t)) (fun M => M.rank ≤ r) ↔
      2*k + min k (1 + Nat.log 2 r) ≤ t := by
  have e := two_budget_cost hk hr (show 1 ≤ 2*r by omega) t
  change _ ↔ Ranks.threshold k r (2*r) ≤ t at e
  rw [Ranks.threshold_double k hr] at e
  refine Iff.trans ?_ e
  constructor
  · intro h M N m n d
    exact h M N m n d.1
  intro h M N m n d
  exact h M N m n ⟨d,(rank_realPart_upper m.1).trans (Nat.mul_le_mul_left 2 d)⟩

theorem two_budget_supports (hk : 1 ≤ k) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (F : Finset (Fin k) → Prop) :
    Complete (paulis (fun w => F (yset w)))
      (fun M => M.rank ≤ r ∧ (reMatrix M).rank ≤ s) ↔
      ∀ S, S.card ≤ Ranks.width k r s → F S := by
  rw [logical_iff _ (fun A => (budget_iff A r s).symm)]
  constructor
  · intro h
    rw [Ranks.width_clip]
    apply (Ranks.exact_supports hk (le_min hr hs) (min_le_right r s) F).mp
    rintro _ _ A B a b ⟨d,e⟩ g
    exact h A B a b ⟨Ranks.rank_mono d (min_le_left _ _),e⟩ g
  intro cover i j A B _ _ lim e
  exact tomography.mp (Ranks.y_upper ((Ranks.table_limits A).mpr lim) (ensemble_rank B)
    (by rw [Fintype.card_fin];exact fun w hw => e _ (cover _ hw)))

theorem real_supports (hk : 1 ≤ k) (hr : 1 ≤ r) (F : Finset (Fin k) → Prop) :
    Complete (paulis (fun w => F (yset w))) (fun M => M.rank ≤ r ∧ IsReal M) ↔
      ∀ S, S.card ≤ Ranks.realWidth k r → F S :=
  (logical_iff _ (fun A => (real_budget_iff A r).symm)).trans (Ranks.exact_real_supports hk hr F)

theorem complex_supports (hk : 1 ≤ k) (hr : 1 ≤ r) (F : Finset (Fin k) → Prop) :
    Complete (paulis (fun w => F (yset w))) (fun M => M.rank ≤ r) ↔
      ∀ S, S.card ≤ 1 + Nat.log 2 r → F S :=
  (logical_iff _ (fun A => (rank_iff A r).symm)).trans (Ranks.exact_complex_supports hk hr F)

assert_kernel_only logical_iff
assert_kernel_only two_budget_cost
assert_kernel_only real_cost
assert_kernel_only complex_cost
assert_kernel_only two_budget_supports
assert_kernel_only real_supports
assert_kernel_only complex_supports
end
end TetraStereo.Clar.Quantum.Spectral
