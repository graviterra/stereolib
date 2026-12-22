import TetraStereo.Gaussian.HatArithmeticRing
import TetraStereo.Gaussian.HatArithmeticCuts

/-!
# Graviterra — the rank order is exactly divisibility on the center

This includes pairs of equal rank. Clearing the finite discrepancy with
a slow power of two makes the divisibility exact. The ideals of the
arithmetic center thus form a chain of strict and weak rank cuts.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

open Filter

variable {S : System} [Module ℚ (Space S)] {N : ℕ → ℕ}
  (d : Dyadic S N) (hn : Tendsto N (along S) atTop)

theorem valuation_ratio {x : Center S} {j : ℕ → ℕ} {a : ℕ → ℤ} (hj : Slow S N j)
    (he : integers S (digits j) * x = integers S a) :
    (valuation d hn).v x = value (scalarSeq S a) := by
  have h : ∀ y, scalarSeq S (digits j) (x.val y) = scalarSeq S a y :=
    fun y => LinearMap.congr_fun (congrArg Subtype.val he) y
  exact tendsto_nhds_unique (value_limit d hj h) (scalar_value_limit d a)

theorem detect (x y : Center S) (h : (valuation d hn).v x ≤ (valuation d hn).v y) : x ∣ y := by
  obtain ⟨j,a,hj,ha⟩ := ratio d hn x
  obtain ⟨k,b,hk,hb⟩ := ratio d hn y
  rw [valuation_ratio d hn hj ha,valuation_ratio d hn hk hb] at h
  obtain ⟨l,c,hl,hc⟩ := compare_seq d h
  have e : integers S (digits l * b) = integers S (a * c) :=
    center_ext S fun z => DFunLike.congr_fun hc z
  rw [map_mul,map_mul] at e
  rw [← (denominator d hj).mul_left_dvd,← (denominator d hk).dvd_mul_left,ha,hb,
    ← (denominator d hl).dvd_mul_left,e]
  exact dvd_mul_right _ _

include d hn in
theorem rank_divisibility (x y : Center S) :
    x ∣ y ↔ imageRank y.val ≤ imageRank x.val := by
  refine ⟨fun h => ?_,fun h => detect d hn x y (sub_le_sub_left h 1)⟩
  have ht : 1 - imageRank x.val ≤ 1 - imageRank y.val := (valuation d hn).monotone h
  linarith only [ht]

include d hn in
theorem ideal_chain (I J : Ideal (Center S)) : I ≤ J ∨ J ≤ I :=
  (valuation d hn).total (detect d hn) I J

include d hn in
theorem rank_cuts (I : Ideal (Center S)) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧
      ((∀ x : Center S, x ∈ I ↔ imageRank x.val ≤ r) ∨
       (0 < r ∧ ∀ x : Center S, x ∈ I ↔ imageRank x.val < r)) := by
  obtain ⟨a,ha,(⟨h,he⟩|⟨h,he⟩)⟩ := (valuation d hn).cut (detect d hn) I
  · refine ⟨1-a,sub_nonneg.mpr h,sub_le_self _ ha,Or.inl ?_⟩
    rw [he]
    intro x
    change a ≤ 1 - imageRank x.val ↔ _
    exact le_sub_comm
  refine ⟨1-a,(sub_pos.mpr h).le,sub_le_self _ ha,Or.inr ⟨sub_pos.mpr h,?_⟩⟩
  rw [he]
  intro x
  change a < 1 - imageRank x.val ↔ _
  exact lt_sub_comm

include d hn in
theorem radical_square [IsLocalRing (Center S)] :
    IsLocalRing.maximalIdeal (Center S) * IsLocalRing.maximalIdeal (Center S) =
      IsLocalRing.maximalIdeal (Center S) :=
  (valuation d hn).radical_idempotent (detect d hn) (full_interval d hn)

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)

theorem gaussian_local :
    let G := Shear.gaussian I u hu
    letI := rational G (regular_int G (Shear.stageShear I u hu) (Shear.regular I u hu))
    IsLocalRing (Center G) := by
  let G := Shear.gaussian I u hu
  letI := rational G (regular_int G (Shear.stageShear I u hu) (Shear.regular I u hu))
  exact center_local (gaussian_dyadic I u hu) (depth_diverges I u hu)

theorem gaussian_residue :
    let G := Shear.gaussian I u hu
    letI := rational G (regular_int G (Shear.stageShear I u hu) (Shear.regular I u hu))
    letI : IsLocalRing (Center G) := gaussian_local I u hu
    let M := IsLocalRing.maximalIdeal (Center G)
    M * M = M ∧ ¬IsNilpotent M ∧
      (∀ x : Center G, IsLocalRing.residue (Center G) x = 0 ↔ imageRank x.val < 1) ∧
      (∀ x y : Center G, x ∣ y ↔ imageRank y.val ≤ imageRank x.val) := by
  let G := Shear.gaussian I u hu
  letI := rational G (regular_int G (Shear.stageShear I u hu) (Shear.regular I u hu))
  letI : IsLocalRing (Center G) := gaussian_local I u hu
  have d := gaussian_dyadic I u hu
  have h := depth_diverges I u hu
  exact ⟨radical_square d h,center_radical d h,residue_test d h,rank_divisibility d h⟩

#print axioms detect
#print axioms rank_divisibility
#print axioms ideal_chain
#print axioms rank_cuts
#print axioms radical_square
#print axioms gaussian_local
#print axioms gaussian_residue

end Graviterra.Hat.Arithmetic
