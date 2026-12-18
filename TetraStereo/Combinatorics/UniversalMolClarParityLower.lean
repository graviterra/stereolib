import TetraStereo.Combinatorics.UniversalMolClarParityPadding

/-! # The lower bound for conjugation-invariant readouts

The norm observable is supplied separately. We need only density
of uniquely recovered coefficients near every nonzero vector.
-/
namespace TetraStereo.Clar.Parity
open Finset Metric Filter Comparison
open scoped Classical Topology ComplexConjugate
noncomputable section
variable {D Ω : Type*} [Fintype D] {r : D} {q : Readout D} {W : Ω → Readout D}

def required (n : ℕ) := if n ≤ 1 then 0 else if n = 2 then 2 else 2 * n - 1

theorem regular_panel (s : Drop r) (e : Ω ↪ Drop (root r))
    (d : ∀ a, a ≠ 0 → ∃ᶠ b in 𝓝 a, Determined q W b) :
    ∃ y ∈ positive (Axes r), Determined q W (emit r y) ∧
      ∃ A : Space (Axes r) ≃L[ℝ] Space (Axes r),
        HasFDerivAt (square (pad q W e)) A.toContinuousLinearMap y := by
  apply dense_regular (square_smooth (pad q W e)) (positive_open _) ⟨fun _ => 1,fun _ => zero_lt_one⟩
  · exact fun z p => centered p (d _ (emit_nonzero p))
  intro y p a z u k
  exact oriented (s := s) p ⟨(u _).le,(u _).le⟩ (pad_aligned e a z k)

theorem readout_lower [Fintype Ω] (q : Readout D) (W : Ω → Readout D)
    (live : ∀ a, a ≠ 0 → 0 < q.read a)
    (d : ∀ a, a ≠ 0 → ∃ᶠ b in 𝓝 a, Determined q W b) :
    required (Fintype.card D) ≤ Fintype.card Ω := by
  by_contra! few
  unfold required at few
  have n : 2 ≤ Fintype.card D := by split_ifs at few <;> omega
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card D by omega)
  obtain ⟨s⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (Drop r) by
    rw [drop_card];omega)
  have fit : Fintype.card Ω ≤ Fintype.card (Drop (root r)) := by
    rw [slots]
    split_ifs at few <;> omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le fit
  obtain ⟨y,p,h,A,g⟩ := regular_panel s e d
  have bound := count_slots g
  have big : 3 ≤ Fintype.card D := by split_ifs at few <;> omega
  apply square_obstruction s big g p _ (pad_aligned e h)
  rwa [pad_root]

assert_kernel_only readout_lower
end
end TetraStereo.Clar.Parity
