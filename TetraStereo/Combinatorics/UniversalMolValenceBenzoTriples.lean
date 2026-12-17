import TetraStereo.Combinatorics.UniversalMolValenceBenzoPanel

/-!
# Distinguishing whole triples without knowing their weights

Keep the same source and the same 28 questions. Each coefficient can
vary independently within a common sign. All three must be active for
the exact four and eight counts. Only the first family needs the two
specified active partners for the one-site-pair distinction.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Benzo
open Equiv Valence Chain

variable (A : Perm Site) (a : Fin 3 → ℝ)

theorem panel_count (choice : A = R ∨ A = S)
    (ha : ∀ t u, 0 ≤ a t * a u) (nz : ∀ t, a t ≠ 0)
    (below : Site → Site → Bool)
    (bits : ∀ j k, (j,k) ∈ questions →
      (below j k = true ↔ many (family A) a (differing j k) < 1/2)) :
    (Finset.univ.filter fun z : Site → Bool => SpinSource.accepts questions below z).card =
      if A 4 = 5 then 4 else 8 := by
  obtain ⟨p,q,r,s⟩ := four_placements
  have active (t : Fin 3) (_ : a t ≠ 0) : SpinSource.Matches source (family A t) := by
    fin_cases t
    · exact p
    · exact q
    change SpinSource.Matches source A
    rcases choice with h|h
    · exact h.symm ▸ r
    exact h.symm ▸ s
  have step (z : Site → Bool) : SpinSource.accepts questions below z = true ↔
      z ∘ P = z ∘ A ∧ z ∘ P = z ∘ Q :=
    (SpinSource.decode (family A) a ha ⟨0,nz 0⟩ active below bits z).trans (common_iff A a nz z)
  simp_rw [step]
  rcases choice with rfl|rfl
  · rw [if_pos (show R 4 = 5 from rfl)]
    exact count pqr
  rw [if_neg (show S 4 ≠ 5 by decide)]
  exact count pqs

theorem distinguish (b : Fin 3 → ℝ)
    (ha : ∀ t u, 0 ≤ a t * a u) (hP : a 0 ≠ 0) (hR : a 2 ≠ 0)
    (hb : ∀ t u, 0 ≤ b t * b u) (live : ∃ t, b t ≠ 0) :
    many (family R) a (differing 4 5) < 1/2 ∧
    many (family S) b (differing 4 5) = 1/2 := by
  constructor
  · have act := lt_of_le_of_ne (ha 0 2) (Ne.symm (mul_ne_zero hP hR))
    have ne : family R 0 4 ≠ family R 2 4 := by decide
    have lt := pair_separates_many (family R) a ha 0 2 act 4 ne
      (fun _ : Unit => P) (fun _ => 1) (by simp)
    simpa only [baseline _ _ _ ne,Finset.sum_const,Finset.card_univ,Fintype.card_unit,
      one_smul,one_mul] using lt
  let z := fun i : Site => decide (pqs.label i = pqs.label 4)
  have hz : Rebuild.Shared (family S) (fun _ => 1) z := by
    apply (common_iff S _ (by simp) z).mpr
    exact ⟨funext fun i => by simp [z,(pqs.edge i).1],
      funext fun i => by simp [z,(pqs.edge i).2]⟩
  have common : Rebuild.Shared (family S) b z :=
    fun t u _ _ => hz t u one_ne_zero one_ne_zero
  obtain ⟨t,ht⟩ := live
  have pos := gram_pos (family S) b hb t t (mul_self_pos.mpr ht)
  exact Rebuild.half_of_shared _ _ pos.ne' common (show z 4 ≠ z 5 by decide)

assert_kernel_only panel_count
assert_kernel_only distinguish
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Benzo
