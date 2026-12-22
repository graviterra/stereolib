import TetraStereo.Gaussian.HatArithmeticQuotient
import TetraStereo.Gaussian.HatArithmeticOrders

/-!
# Graviterra — the quotient in intrinsic dyadic orders

The allowed denominators are exactly the scalar sequences whose least
clearing exponents are sublinear. The rank defect is the ultrafilter limit
of the positive ordinary order, truncated at the stage depth and normalized
by that depth. Both exponents are defined in the compatible dyadic field.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Sequences

open Filter Function Graviterra.Dyadic Orders
open scoped Topology

variable {S : System} {N : ℕ → ℕ}

theorem moderate_order (x : ℕ → Field2) :
    x ∈ moderate S N ↔ Slow S N (needed ∘ x) := by
  rw [moderate_iff]
  constructor
  · rintro ⟨j,a,hj,ha⟩
    unfold Slow at *
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hj
      (fun i => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
    intro i
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ((least (x i) (j i)).mpr ⟨a i,ha i⟩))
      (Nat.cast_nonneg _)
  intro hx
  exact ⟨_,numerator ∘ x,hx,fun i => numerator_eq (x i)⟩

def normalized (N : ℕ → ℕ) (x : ℕ → Field2) (i : ℕ) :=
  (positiveOrder (N i) (x i) : ℝ) / N i

variable [Module ℚ (Space S)] (d : Dyadic S N) (hn : Tendsto N (along S) atTop)

theorem exact_order (x : moderate S N) :
    Tendsto (normalized N x.val) (along S) (𝓝 (value ((model d hn).action x).val)) :=
  rank_limit d hn x (a := numerator ∘ x.val) ((moderate_order x.val).mp x.property)
    (fun i => numerator_eq (x.val i))

def RankedQuotient (S : System) [Module ℚ (Space S)] (N : ℕ → ℕ) : Prop :=
  ∃ (J : Ideal (moderate S N)) (e : (moderate S N ⧸ J) ≃+* Center S),
    (∀ x : moderate S N, x ∈ J ↔ Tendsto (normalized N x.val) (along S) (𝓝 1)) ∧
    (∀ x : moderate S N, Tendsto (normalized N x.val) (along S)
      (𝓝 (1 - imageRank (e (Ideal.Quotient.mk J x)).val)))

include d hn in
theorem ranked_quotient : RankedQuotient S N := by
  refine ⟨RingHom.ker (model d hn).action,(model d hn).iso,?_,exact_order d hn⟩
  intro x
  rw [RingHom.mem_ker,← (valuation d hn).zero]
  constructor
  · intro h
    have ht := exact_order d hn x
    change value ((model d hn).action x).val = 1 at h
    rwa [h] at ht
  exact fun ht => tendsto_nhds_unique (exact_order d hn x) ht

theorem gaussian_normalized (I : Type) [Fintype I] [Nonempty I]
    (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    let G := Shear.gaussian I u hu
    letI := rational G (gaussianAlphabet I u hu).good
    RankedQuotient G Shear.depth := by
  let G := Shear.gaussian I u hu
  letI := rational G (gaussianAlphabet I u hu).good
  exact ranked_quotient (gaussian_dyadic I u hu) (depth_diverges I u hu)

#print axioms moderate_order
#print axioms exact_order
#print axioms ranked_quotient
#print axioms gaussian_normalized

end Graviterra.Hat.Arithmetic.Sequences
