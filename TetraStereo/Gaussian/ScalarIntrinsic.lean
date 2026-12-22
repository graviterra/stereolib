import TetraStereo.Gaussian.ScalarRealization
import TetraStereo.Gaussian.ScalarRegularAction
import TetraStereo.Gaussian.ScalarOccupancy

/-!
# Graviterra — the scalar role is not determined by the Gaussian observations

The arithmetic function quotient has N readout positions at depth N, with
2N⁴ tensor slots and one component for each of the 168 binary frames.
There are no assumptions about the distribution of the cuts. The theorem
keeps the larger family of arbitrary componentwise adapted frames and
real scores. This includes the covariant seven-reading inputs.

'main' applies to every cofinal ultrafilter. 'unconditional' is the
closed existence theorem, with the rational vector structure constructed
on these same vectors. 'avoid' permits any prescribed countable exclusions.
-/

noncomputable section
namespace Graviterra.Gaussian.Seven

open Function Hat Shear ScalarTerms ScalarTable
abbrev Γ := Binary.Sym

variable (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)

abbrev W := V Γ u hu
abbrev U := shear Γ u hu
abbrev M (c : Dyadic.Field2) := action Γ u hu c

def reports (B : Frames Γ) (p : Tests Γ) : Cuts Γ :=
  fun n i => physical n (B n i) (p n i)

section
variable [Module ℚ (W u hu)]

theorem contains_reports (B : Frames Γ) (p : Tests Γ) (K : Type) [Fintype K] :
    (observed Γ u hu).has (hat (frameCut (reports B p) K u hu)) :=
  has_tests u hu (fun n i => inOrder (B n i) occupancy)
    (fun n i => normalized (p n i)) K

structure Solution (c : Dyadic.Field2) (j : W u hu ≃ₗ[ℚ] W u hu) : Prop where
  twice : Involutive j
  forward : ∀ x, j (U u hu x) = M u hu c (j x)
  backward : ∀ x, j (M u hu c x) = U u hu (j x)
  frame : ∀ g : Γ, ∀ x, j (Gaussian.left u hu g x) = Gaussian.left u hu g (j x)
  cuts : ∀ (B : Frames Γ) (p : Tests Γ) (K : Type) [Fintype K],
    (fun v => j ∘ v) '' hat (frameCut (reports B p) K u hu) =
      hat (frameCut (reports B p) K u hu)
  fixed : ∀ {K : Type} [Fintype K] {P : Set (K → W u hu)}, (bare Γ u hu).has P →
    (fun v => j ∘ v) '' P = P
  roles : Reversal Γ u hu c j
  changes : ¬ ∀ T ∈ arithmeticOperators Γ u hu, j ∘ T ∘ j.symm ∈ arithmeticOperators Γ u hu
  missing : ¬ (observed Γ u hu).has (ScalarTerms.graph (M u hu c))

theorem realize :
    ∃ bad : Set Dyadic.Field2, bad.Countable ∧ ∀ c ∉ bad, ∃ j, Solution u hu c j := by
  obtain ⟨bad,hb,h⟩ := witnesses u hu (codes Γ)
  refine ⟨bad,hb,?_⟩
  intro c hc
  obtain ⟨j,hj⟩ := h c hc
  refine ⟨j,hj.twice,hj.forward,hj.backward,?_,?_,?_,reversal u hu hj,hj.moved,
    no_partner_graph u hu hj⟩
  · exact Witness.left_commute u hu hj
  · exact fun B p K _ => hj.setwise (contains_reports u hu B p K)
  exact fun {_} [_] {_} hp => old_fixed u hu hj hp

end
theorem main :
    letI := scalars Γ u hu
    Fintype.card Γ = 168 ∧
    (∀ c, Gap (ranked (model Γ u hu)) (M u hu c) (U u hu)) ∧
    (∀ Y : W u hu → W u hu,
      (observed Γ u hu).has (ScalarTerms.graph Y) ∨ Central (ambient (model Γ u hu)) Y →
      Gap (ranked (model Γ u hu)) Y (U u hu)) ∧
    (¬ (observed Γ u hu).has (ScalarTerms.graph (U u hu))) ∧
    ∃ bad : Set Dyadic.Field2, bad.Countable ∧ ∀ c ∉ bad, ∃ j, Solution u hu c j := by
  letI := scalars Γ u hu
  refine ⟨Binary.order,ordinary_gap Γ u hu,?_,no_graph Γ u hu,realize u hu⟩
  exact fun _ h => h.elim (observed_gap u hu) (central_gap u hu)

theorem avoid {excluded : Set Dyadic.Field2} (h : excluded.Countable) :
    letI := scalars Γ u hu
    ∃ c ∉ excluded, ∃ j, Solution u hu c j := by
  letI := scalars Γ u hu
  obtain ⟨bad,hb,f⟩ := realize u hu
  obtain ⟨c,hc⟩ := Dyadic.outside (hb.union h)
  exact ⟨c,fun e => hc (.inr e),f c (fun e => hc (.inl e))⟩

theorem unconditional :
    ∃ (v : Ultrafilter ℕ) (hv : (v : Filter ℕ) ≤ Filter.atTop),
      letI := scalars Γ v hv
      ∃ c j, Solution v hv c j ∧ Gap (ranked (model Γ v hv)) (M v hv c) (U v hv) := by
  obtain ⟨v,hv⟩ := Ultrafilter.exists_le (Filter.atTop : Filter ℕ)
  letI := scalars Γ v hv
  obtain ⟨c,_,j,sol⟩ := avoid v hv (Set.countable_empty (α := Dyadic.Field2))
  exact ⟨v,hv,c,j,sol,ordinary_gap Γ v hv c⟩

#print axioms contains_reports
#print axioms realize
#print axioms main
#print axioms avoid
#print axioms unconditional

end Graviterra.Gaussian.Seven
end
