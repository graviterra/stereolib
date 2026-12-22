import TetraStereo.Gaussian.ScalarColumnFractional

/-!
# Graviterra — the best real constant for prediction on old quotients

Charge only the rank of the input modulo the old zero class. The
least valid constant is itself valid. It belongs to the unit interval.
A rate definition by inequalities handles zero domains literally.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S}
  {J : Type} [Fintype J] {R : Set (J ⊕ J → Space S)} {Z : Set (J → Space S)}
  {a b : ℝ}

structure QuotientTest (D : Old (Space S)) (R : Set (J ⊕ J → Space S))
    (Z : Set (J → Space S)) : Prop where
  relation : D.has R
  zero : D.has Z
  vertical : VerticalIn R Z
  saturated : rect Z Z ⊆ R

def Controls (D : Old (Space S)) (X : Space S →+ Space S) (a : ℝ) : Prop :=
  0 ≤ a ∧ ∀ {J : Type} [Fintype J] {R : Set (J ⊕ J → Space S)} {Z : Set (J → Space S)},
    QuotientTest D R Z → rank (agreement R X) - rank Z ≤ a * (rank (start R) - rank Z)

def rate (D : Old (Space S)) (X : Space S →+ Space S) :=
  sInf {a : ℝ | Controls D X a}

theorem QuotientTest.inside (h : QuotientTest D R Z) (k : Preserves D X) :
    Z ⊆ agreement R X :=
  fun _ hv => mem_agreement.mpr (h.saturated ⟨hv,k h.zero _ hv⟩)

omit [Fintype J] in
theorem agree_in : agreement R X ⊆ start R :=
  image_mono fun _ h => h.1

theorem QuotientTest.domain (hd : InAmbient (ambient S) D) (h : QuotientTest D R Z) :
    Z ⊆ start R :=
  fun v hv => ⟨Sum.elim v 0,h.saturated ⟨hv,(ambient S).zero (hd h.zero)⟩,rfl⟩

variable (hd : InAmbient (ambient S) D) (hx : (ambient S).alg.has (ScalarTerms.graph X))
include hd

theorem QuotientTest.cost_nonneg (h : QuotientTest D R Z) : 0 ≤ rank (start R) - rank Z :=
  sub_nonneg.mpr (mono (ranks S) (hd h.zero) (hd (start_old h.relation)) (h.domain hd))

theorem Controls.weaken (h : Controls D X a) (le : a ≤ b) : Controls D X b :=
  ⟨h.1.trans le,fun p => (h.2 p).trans (mul_le_mul_of_nonneg_right le
    (QuotientTest.cost_nonneg hd p))⟩

include hx
theorem control_one : Controls D X 1 := by
  refine ⟨zero_le_one,?_⟩
  intro J _ R Z h
  rw [one_mul]
  exact sub_le_sub (mono (ranks S) (agreement_has (hd h.relation) hx)
    (hd (start_old h.relation)) agree_in) le_rfl

theorem rate_nonneg : 0 ≤ rate D X :=
  le_csInf ⟨_,control_one hd hx⟩ (fun _ h => h.1)

omit hd hx in
theorem rate_le (h : Controls D X a) : rate D X ≤ a :=
  csInf_le (show BddBelow {b | Controls D X b} from ⟨0,fun _ g => g.1⟩) h

theorem rate_bound : rate D X ≤ 1 := rate_le (control_one hd hx)

theorem optimal : Controls D X (rate D X) := by
  refine ⟨rate_nonneg hd hx,?_⟩
  intro J _ R Z h
  rcases (h.cost_nonneg hd).eq_or_lt with he|lt
  · have a := (control_one hd hx).2 h
    rwa [← he,mul_zero] at a ⊢
  apply (div_le_iff₀ lt).mp
  exact le_csInf ⟨_,control_one hd hx⟩ fun _ hb => (div_le_iff₀ lt).mpr (hb.2 h)

theorem controls_iff : Controls D X a ↔ rate D X ≤ a :=
  ⟨rate_le,Controls.weaken hd (optimal hd hx)⟩

theorem rate_iff {q : ℝ} (hq : 0 < q) :
    q * rate D X ≤ 1 ↔
      ∀ {K : Type} [Fintype K] {T : Set (K ⊕ K → Space S)} {Y : Set (K → Space S)},
        QuotientTest D T Y → valueAt X q T Y ≤ 0 := by
  constructor
  · intro e K _ T Y h
    rw [valueAt]
    apply sub_nonpos.mpr
    apply (mul_le_mul_of_nonneg_left ((optimal hd hx).2 h) hq.le).trans
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (h.cost_nonneg hd) e
  intro h
  rw [mul_comm,← le_div_iff₀ hq,← controls_iff hd hx]
  refine ⟨by positivity,?_⟩
  intro K _ T Y g
  have a := sub_nonpos.mp (h g)
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hq,mul_comm]
  exact a

#print axioms QuotientTest.domain
#print axioms control_one
#print axioms rate_nonneg
#print axioms rate_bound
#print axioms optimal
#print axioms controls_iff
#print axioms rate_iff

end Graviterra.ScalarIteration
end
