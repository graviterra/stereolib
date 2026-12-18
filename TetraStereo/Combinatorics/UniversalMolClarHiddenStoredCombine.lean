import TetraStereo.Combinatorics.UniversalMolClarHiddenStoredLedger

/-! # Recursion for the two-sided interleaved copy ledger -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch
open scoped Classical ComplexConjugate
noncomputable section

namespace Stored

variable {K : Type*} {p q r t δ : ℝ} {n d : ℕ} {P Q R : K → ℝ} {A B : K → Result}
  {x y : Result}

theorem reverse_geom (p q : ℝ) : geom q p = geom p q := mul_comm _ _

theorem combine (E : Finset K) (lo : 0 ≤ δ) (hi : δ ≤ 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (le : r ≤ geom p q)
    (s : ∑ z ∈ E, P z = p) (t : ∑ z ∈ E, Q z = q)
    (step : (1-δ)^d * r ≤ ∑ z ∈ E, R z)
    (h : ∀ z ∈ E, Ledger δ n (P z) (Q z) (R z) (A z) (B z)) :
    Ledger δ (d+n) p q r (bill E d p A) (bill E d q B) := by
  have a := fun z hz => (h z hz).left
  have b := fun z hz => (h z hz).right
  have total := bill_agreement E d s t a b
  refine ⟨bill_bounded E d hp s a,bill_bounded E d hq t b,aggregate_cap E hi step total
    (fun z hz => (h z hz).cap),aggregate_both E lo hi hr le step
    (fun z hz => (a z hz).paid) (fun z hz => (b z hz).paid) hp hq total
      (fun z hz => (h z hz).both),?_,?_⟩
  · exact aggregate_side E lo hi hp hq hr le s t step
      (fun z hz => (a z hz).lower) (fun z hz => (b z hz).lower) (fun z hz => (h z hz).first)
  have v := aggregate_side E lo hi hq hp hr (le.trans_eq (reverse_geom _ _)) t s step
    (fun z hz => sub_nonneg.mpr (b z hz).upper) (fun z hz => sub_nonneg.mpr (a z hz).upper)
    (C := fun z => (B z).copies) (fun z hz => (h z hz).second)
  rw [sum_sub_distrib,sum_sub_distrib,s,t] at v
  exact v

assert_kernel_only combine

end Stored

end
end TetraStereo.Clar.Hidden
