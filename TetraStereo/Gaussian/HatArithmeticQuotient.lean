import TetraStereo.Gaussian.HatArithmeticSequences

/-!
# Graviterra — a sequence quotient model with exact rank formula

Use all sequences of ordinary dyadic numbers admitting a slow denominator.
A scalar of limiting truncated valuation one disappears. Quotienting by
this ideal already identifies changes off an ultrafilter-large set, so
there is no need to first pass to a field ultraproduct.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Sequences

open Function Filter Graviterra.Dyadic
open scoped Topology

def limiting (S : System) (N : ℕ → ℕ) (x : ℕ → Field2) (r : ℝ) :=
  ∃ j a, Slow S N j ∧ clears x j a ∧
    Tendsto (fun i => truncated (N i) (sample N a i)) (along S) (𝓝 r)

variable {S : System} [Module ℚ (Space S)] {N : ℕ → ℕ}
  (d : Dyadic S N) (hn : Tendsto N (along S) atTop)

theorem rank_limit (x : moderate S N) {j : ℕ → ℕ} {a : ℕ → Int2}
    (hj : Slow S N j) (ha : clears x.val j a) :
    Tendsto (fun i => truncated (N i) (sample N a i)) (along S)
      (𝓝 (value ((model d hn).action x).val)) := by
  have he : integralAction d (asIntegral (digits j)) * (model d hn).action x =
      integralAction d a :=
    (model d hn).spec x _ ⟨j,hj,rfl⟩ a ((clears_iff _ _ _).mp ha)
  rw [integral_eq] at he
  apply value_limit d hj
  intro v
  change (integers S (digits j) * (model d hn).action x).val v = _
  rw [he]
  exact DFunLike.congr_fun (sampled d a) v

theorem rank_formula (x : moderate S N) (r : ℝ) :
    limiting S N x.val r ↔ value ((model d hn).action x).val = r := by
  constructor
  · rintro ⟨j,a,hj,ha,ht⟩
    exact tendsto_nhds_unique (rank_limit d hn x hj ha) ht
  rintro rfl
  obtain ⟨j,a,hj,ha⟩ := (moderate_iff _).mp x.property
  exact ⟨j,a,hj,ha,rank_limit d hn x hj ha⟩

def PresentedCenter (S : System) [Module ℚ (Space S)] (N : ℕ → ℕ) : Prop :=
  ∃ (J : Ideal (moderate S N)) (e : (moderate S N ⧸ J) ≃+* Center S),
    (∀ x : moderate S N, x ∈ J ↔ limiting S N x.val 1) ∧
    (∀ (x : moderate S N) (r : ℝ), limiting S N x.val r ↔
      1 - imageRank (e (Ideal.Quotient.mk J x)).val = r)

include d hn in
theorem presentation : PresentedCenter S N := by
  refine ⟨RingHom.ker (model d hn).action,(model d hn).iso,?_,rank_formula d hn⟩
  intro x
  rw [RingHom.mem_ker,rank_formula d hn]
  exact ((valuation d hn).zero _).symm

theorem gaussian_quotient (I : Type) [Fintype I] [Nonempty I]
    (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    let G := Shear.gaussian I u hu
    letI := rational G (gaussianAlphabet I u hu).good
    PresentedCenter G Shear.depth := by
  let G := Shear.gaussian I u hu
  letI := rational G (gaussianAlphabet I u hu).good
  exact presentation (gaussian_dyadic I u hu) (depth_diverges I u hu)

#print axioms rank_limit
#print axioms rank_formula
#print axioms presentation
#print axioms gaussian_quotient

end Graviterra.Hat.Arithmetic.Sequences
