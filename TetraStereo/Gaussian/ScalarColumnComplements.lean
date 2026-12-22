import TetraStereo.Gaussian.ScalarColumnDiscount

/-!
# Graviterra — sharpness for ordinary input cost

To convert the quotient optimum into equality for arbitrary projected
observations, it suffices that old labels have approximately complementary
old labels in each arity. Only the reference's zero class needs splitting.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D : Old (Space S)} {X U : Space S →+ Space S}
  {J : Type} [Fintype J] {Y Z L B : Set (J → Space S)}
  {R : Set (J ⊕ J → Space S)} {a : ℝ}

def ApproxComplements (D : Old (Space S)) :=
  ∀ {J : Type} [Fintype J] {Z : Set (J → Space S)}, D.has Z →
    ∀ ε : ℝ, 0 < ε → ∃ L, D.has L ∧
      (Fintype.card J : ℝ) ≤ rank Z + rank L - 2*rank (Z ∩ L) + ε

omit [Fintype J] in
theorem restricted_start :
    start (restrictInput R Sum.inl L) = start R ∩ L := by
  ext x
  constructor
  · rintro ⟨v,hv,rfl⟩; exact ⟨⟨v,hv.1,rfl⟩,hv.2⟩
  rintro ⟨⟨v,hv,rfl⟩,h⟩; exact ⟨v,⟨hv,h⟩,rfl⟩

omit [Fintype J] in
theorem restricted_agreement :
    agreement (restrictInput R Sum.inl L) X = agreement R X ∩ L := by
  ext v
  rw [Set.mem_inter_iff,mem_agreement,mem_agreement]
  rfl

theorem extra_cost (hb : (ambient S).alg.has B) (hz : (ambient S).alg.has Z)
    (hl : (ambient S).alg.has L) (s : Z ⊆ B) :
    rank (B ∩ L) ≤ rank B - rank Z + rank (Z ∩ L) := by
  have f : rank (plus Z L) ≤ rank (plus B L) :=
    mono (ranks S) (plus_has (ranks S) hz hl) (plus_has (ranks S) hb hl)
      (plus_mono s Subset.rfl)
  have m : rank (plus B L) + rank (B ∩ L) = rank B + rank L := modular (ranks S) hb hl
  have n : rank (plus Z L) + rank (Z ∩ L) = rank Z + rank L := modular (ranks S) hz hl
  linarith only [m,n,f]

theorem contact_cost (hy : (ambient S).alg.has Y) (hl : (ambient S).alg.has L) :
    rank Y + rank L - Fintype.card J ≤ rank (Y ∩ L) := by
  have m : rank (plus Y L) + rank (Y ∩ L) = rank Y + rank L := modular (ranks S) hy hl
  have b : rank (plus Y L) ≤ Fintype.card J := bound (ranks S) (plus_has (ranks S) hy hl)
  linarith only [m,b]

variable (hd : InAmbient (ambient S) D)
  (hu : Admissible D U) (hx : (ambient S).alg.has (ScalarTerms.graph X))
  (splitD : ApproxComplements D)
include hd hu hx splitD

theorem Accuracy.controls (acc : Accuracy D X U a) : Controls D X a := by
  rcases le_total 1 a with hi|lo
  · exact Controls.weaken hd (control_one hd hx) hi
  refine ⟨acc.1,?_⟩
  intro J _ R Z p
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨L,hl,e⟩ := splitD p.zero ε hε
  have f := acc.2 (restrict_has Sum.inl p.relation hl) Sum.inl Sum.inr Sum.inl
  change |rank (agreement (restrictInput R Sum.inl L) X) -
    rank (agreement (restrictInput R Sum.inl L) U)| ≤ a * rank (start (restrictInput R Sum.inl L)) at f
  rw [restricted_agreement,restricted_agreement,p.reference hd hu,restricted_start] at f
  have b := extra_cost (hd (start_old p.relation)) (hd p.zero) (hd hl) (p.domain hd)
  have c := contact_cost (agreement_has (hd p.relation) hx) (hd hl)
  have o : 0 ≤ rank (Z ∩ L) := nonneg (ranks S) (hd (D.cap p.zero hl))
  have u := mul_le_mul_of_nonneg_right lo o
  linarith only [e,c,(le_abs_self _).trans f,mul_le_mul_of_nonneg_left b acc.1,u]

variable [Module ℚ (Space S)] (cl : ScalarGenerated.Closed (ambient S) D)
  (l : WithLinear D ℚ) (keep : Preserves D X)
include cl l keep

theorem accuracy_iff : Accuracy D X U a ↔ rate D X ≤ a := by
  refine ⟨fun h => rate_le (h.controls hd hu hx splitD),?_⟩
  intro le
  refine ⟨(rate_nonneg hd hx).trans le,?_⟩
  intro I J K _ _ _ P hp i o k
  have h : 0 ≤ rank (select i '' P) :=
    nonneg (ranks S) (image_has (select_has (ambient S).alg i) (hd hp))
  exact ((accuracy hd cl l hu hx keep).2 hp i o k).trans (mul_le_mul_of_nonneg_right le h)

#print axioms extra_cost
#print axioms contact_cost
#print axioms Accuracy.controls
#print axioms accuracy_iff

end Graviterra.ScalarIteration
end
