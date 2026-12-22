import TetraStereo.Gaussian.ScalarColumnError

/-!
# Graviterra — an observable supremum without a complement assumption

Use the input as the readout. Charge its original rank minus the rank
of inputs already successful at the avoiding reference. The optimal
constant is precisely the quotient prediction rate. Other readouts
still have the bound with undiscounted input rank.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D : Old (Space S)} {X U : Space S →+ Space S}
  {I J : Type} [Fintype I] [Fintype J] {P : Set (I → Space S)}
  {R : Set (J ⊕ J → Space S)} {Z : Set (J → Space S)} {a : ℝ}

def Discount (D : Old (Space S)) (X U : Space S →+ Space S) (a : ℝ) :=
  0 ≤ a ∧ ∀ {I J : Type} [Fintype I] [Fintype J] {P : Set (I → Space S)},
    D.has P → ∀ i o : J → I, score (ranked S) P i o i X - score (ranked S) P i o i U ≤
      a * (rank (select i '' P) - score (ranked S) P i o i U)

variable (hd : InAmbient (ambient S) D)
include hd

theorem QuotientTest.deterministic (h : QuotientTest D R Z) (v : J ⊕ J → Space S)
    (hv : v ∈ R) (hZ : select Sum.inl v ∈ Z) : select Sum.inr v ∈ Z := by
  let y : J ⊕ J → Space S := Sum.elim (select Sum.inl v) 0
  have hy : y ∈ R := h.saturated ⟨hZ,(ambient S).zero (hd h.zero)⟩
  have hz : (v-y) ∘ Sum.inl = 0 := sub_self (select Sum.inl v)
  have e : select Sum.inr v - 0 ∈ Z := h.vertical _ ((ambient S).diff (hd h.relation) hv hy) hz
  rwa [sub_zero] at e

variable (hu : Admissible D U)
include hu

theorem QuotientTest.reference (h : QuotientTest D R Z) :
    agreement R U = Z := by
  refine Subset.antisymm ?_ (h.inside hu.keep)
  rintro _ ⟨v,hv,rfl⟩
  exact hu.avoids h.relation h.zero Sum.inl Sum.inr (h.deterministic hd) v hv.1
    (funext ((res_zero _ _ _ _).mp hv.2))

theorem Discount.controls (h : Discount D X U a) : Controls D X a := by
  refine ⟨h.1,?_⟩
  intro J _ R Z p
  have e := h.2 p.relation Sum.inl Sum.inr
  change rank (agreement R X) - rank (agreement R U) ≤
    a * (rank (start R) - rank (agreement R U)) at e
  rwa [p.reference hd hu] at e

variable (i o : J → I)
omit hd hu [Fintype I] [Fintype J] in
theorem input_part :
    part (residual i o X) (part (select i) P) = part (residual i o U) (part (select i) P) := by
  ext v
  apply and_congr_right
  intro h
  rw [res_zero,res_zero]
  exact forall_congr' fun j => by
    have a : v (i j) = 0 := congrFun h.2 j
    rw [a,X.map_zero,U.map_zero]

theorem discount_cost (hp : D.has P) (hz : D.has Z)
    (det : VerticalIn (saturation i o P Z) Z) :
    rank (start (saturation i o P Z)) - rank Z ≤
      rank (select i '' P) - score (ranked S) P i o i U := by
  have h : response P i o i U ⊆ select i '' P ∩ Z := by
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨⟨_,hw.1,rfl⟩,hu.avoids hp hz i o (of_vertical i o (hd hz) det) w hw.1
      (funext ((res_zero _ _ _ _).mp hw.2))⟩
  have f := select_has (ambient S).alg i
  have b := image_has f (hd hp)
  have m : rank (plus (select i '' P) Z) + rank (select i '' P ∩ Z) =
      rank (select i '' P) + rank Z := modular (ranks S) b (hd hz)
  have lo : score (ranked S) P i o i U ≤ rank (select i '' P ∩ Z) :=
    mono (ranks S) (image_has f (part_has (graph_residual i o hu.graph) (hd hp)))
      ((ambient S).alg.cap b (hd hz)) h
  rw [saturated_start i o (hd hz)]
  linarith only [m,lo]

variable [Module ℚ (Space S)] (cl : ScalarGenerated.Closed (ambient S) D)
  (l : WithLinear D ℚ)
  (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X)
include cl l hx keep

theorem Controls.discount (h : Controls D X a) : Discount D X U a := by
  refine ⟨h.1,?_⟩
  intro I J _ _ P hp i o
  obtain ⟨Z,hz,hr,det,f⟩ := quotient_formula i o hd l cl hu hp
  have e := (f X hx keep).2
  rw [projected i o i (hd hp) hx,projected i o i (hd hp) hu.graph,
    input_part (X := X) (U := U) i o,add_sub_add_right_eq_sub] at e
  rw [e]
  exact (h.2 ⟨hr,hz,det,includes_rect i o (hd hp)⟩).trans
    (mul_le_mul_of_nonneg_left (discount_cost hd hu i o hp hz det) h.1)

theorem discount_iff : Discount D X U a ↔ rate D X ≤ a :=
  ⟨fun h => rate_le (h.controls hd hu),fun h =>
    Controls.discount hd hu cl l hx keep ((controls_iff hd hx).mpr h)⟩

#print axioms QuotientTest.reference
#print axioms Discount.controls
#print axioms discount_cost
#print axioms Controls.discount
#print axioms discount_iff

end Graviterra.ScalarIteration
end
