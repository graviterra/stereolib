import TetraStereo.Combinatorics.UniversalMolClarTorCostData

/-! # Off-axis cost in complete physical settings

Each nonidentity setting uses arbitrary local orthonormal readout
bases with the stated Pauli axes. Equality of all outcome probabilities
in the affordable settings is equivalent to equality of the correlators.
This argument does not assume that either ensemble lies in the code.
-/
namespace TetraStereo.Clar.TorCost
open Finset Inertia Letter Quantum Torus
open scoped Classical ComplexConjugate
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J] {h i n t : ℕ} {r : Bool}

theorem z_iff {A : Ens (Spin J) i} {B : Ens (Spin J) n} :
    SameZ A B ↔ ∀ w, ZWord w → read A (matrix w) = read B (matrix w) := by
  constructor
  · exact fun e _ g => e.agree (diagonal_matrix g)
  intro e x
  rw [← pair_single (gram A),← pair_single (gram B),← tens_single]
  let P := fun M => ∃ a, (a = one ∨ a = Z) ∧ M = pauli a
  have p (j : J) : Span P (single (x j) (x j)) := by
    have d : diagPart (single (x j) (x j)) = single (x j) (x j) := by
      funext a b
      cases a <;> cases b <;> cases x j <;> simp [diagPart,single]
    rw [← d]
    have u : Span P eye := .atom ⟨one,Or.inl rfl,pauli_one.symm⟩
    exact span_diag u (.atom ⟨Z,Or.inr rfl,rfl⟩) _
  apply Span.equal (tens_span (fun j => single (x j) (x j)) (P := fun _ => P) p)
  rintro _ ⟨M,H,rfl⟩
  unfold P at H
  choose w hw using H
  rw [show M = pauli ∘ w from funext fun j => (hw j).2]
  exact e _ fun j => (hw j).1

def selects (s : Quantum.Word J) (V : J → Obs Bool) :=
  ∀ j, Ortho (V j) 1 ∧ pull (V j) (pauli Z) = pauli (s j)

omit [Fintype J] [DecidableEq J] in
theorem select_exists (s : Quantum.Word J) (g : ∀ j, s j ≠ one) : ∃ V, selects s V := by
  suffices p : ∀ j, ∃ U, Ortho U 1 ∧ pull U (pauli Z) = pauli (s j) by
    choose V v using p
    exact ⟨V,v⟩
  intro j
  by_cases z : s j = Z
  · rw [z]
    refine ⟨eye,⟨one_ne_zero,?_⟩,?_⟩ <;> funext a b <;>
      simp [pull,form,eye,scaled,ite_mul,mul_ite]
  have e : s j = X ∨ s j = Y := by
    have u := g j
    cases m : s j <;> simp_all
  obtain ⟨U,_,q⟩ := rotations _ e
  exact ⟨U,q⟩

def restrict (s w : Quantum.Word J) : Quantum.Word J :=
  fun j => if w j = one then one else s j

theorem rotate {V : J → Obs Bool} {s w : Quantum.Word J} (a : selects s V) (p : ZWord w) :
    pull (tens V) (matrix w) = matrix (restrict s w) := by
  rw [matrix,pull_tens,matrix]
  congr 1
  funext j
  rcases p j with e|e
  · simp [restrict,e,(a j).1.2,show scaled 1 (eye : Obs Bool) = eye by funext x y;simp [scaled]]
  · simp [restrict,e,(a j).2]

def Settings (r : Bool) (t : ℕ) (A : Ens (Torus.State h) i) (B : Ens (Torus.State h) n) :=
  ∀ s : Pattern h, (∀ j, s j ≠ one) → permitted r s → (univ.filter fun j => s j ≠ Z).card ≤ t →
    ∀ V, selects s V → SameZ (encode (tens V) A) (encode (tens V) B)

theorem settings_iff {A : Ens (Torus.State h) i} {B : Ens (Torus.State h) n} :
    Settings r t A B ↔ AxisData r t A B := by
  constructor
  · intro d w g b
    let s := axis ∘ w
    let v := fun j => if w j = one then one else Z
    have p (j) : s j ≠ one := by simp only [s,Function.comp_apply]; cases w j <;> decide
    have q : permitted r s := by
      intro u j
      have m := g u j
      unfold s
      cases e : w j <;> simp_all [axis]
    have f : (univ.filter fun j => s j ≠ Z).card ≤ t := by
      apply le_trans _ b
      apply card_le_card
      intro j hj
      simp only [mem_filter,mem_univ,true_and,s,Function.comp_apply] at *
      cases e : w j <;> simp_all [axis]
    have z : ZWord v := by intro j; unfold v; split <;> simp
    have u : restrict s v = w := by
      funext j
      simp only [restrict,s,v,Function.comp_apply]
      cases w j <;> rfl
    obtain ⟨V,a⟩ := select_exists s p
    have e := z_iff.mp (d s p q f V a) v z
    rwa [compress,compress,rotate a z,u] at e
  · intro d s _ g b V a
    apply z_iff.mpr
    intro w p
    rw [compress,compress,rotate a p]
    apply d
    · intro u j
      unfold restrict
      split
      · decide
      · exact g u j
    · apply le_trans _ b
      apply card_le_card
      intro j hj
      simp only [mem_filter,mem_univ,true_and,restrict] at hj ⊢
      split at hj
      · exact (hj.1 rfl).elim
      · exact hj.2

assert_kernel_only z_iff
assert_kernel_only settings_iff
end
end TetraStereo.Clar.TorCost
