import TetraStereo.Gaussian.HatArithmeticIdeals
import TetraStereo.Gaussian.HatArithmeticStandard

/-!
# Graviterra — intrinsic recovery of the ordinary dyadic integers

Inside the residue field of the actual arithmetic center, the square
formula defines a subring. Its quotient by the intersection of the
standard powers of two is the ordinary ring of compatible residues.
The statement requires no choice of a coefficient field.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

open Filter Function
open scoped Topology

variable {S : System} {N : ℕ → ℕ} (d : Dyadic S N) (hn : Tendsto N (along S) atTop)

theorem den_eq (j : ℕ → ℕ) : den j = digits j := by
  funext i
  rw [den,digits,Nat.cast_pow,Nat.cast_ofNat]

include hn in
theorem Slow.const (m : ℕ) : Slow S N (fun _ => m) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)

include hn in
theorem Slow.precision {j : ℕ → ℕ} (hj : Slow S N j) :
    Slow S N (fun i => 2*j i+3) := by
  have h := (hj.add hj).add (Slow.const hn 3)
  simpa only [Slow,Pi.add_apply,two_mul] using h

include d in
theorem significant {a : ℕ → ℤ} (ha : 0 < value (scalarSeq S a)) {j : ℕ → ℕ}
    (hj : Slow S N j) : ∀ᶠ i in along S, (2:ℤ)^j i ∣ a i := by
  unfold Slow at hj
  filter_upwards [hj.eventually_lt (scalar_value_limit d a) ha] with i hi
  have h : j i < bits (N i) (a i) :=
    Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right (show (0:ℝ) < N i from Nat.cast_pos.mpr (d.pos i))).mp hi)
  exact (pow_dvd_pow _ h.le).trans (bits_dvd _ _)

include d in
theorem at_depth {a : ℕ → ℤ} (h : ∀ᶠ i in along S, (2:ℤ)^N i ∣ a i) :
    value (scalarSeq S a) = 1 := by
  apply tendsto_nhds_unique (scalar_value_limit d a)
  apply tendsto_const_nhds.congr'
  filter_upwards [h] with i hi
  have he := le_antisymm (bits_le (N i) (a i)) ((le_bits le_rfl).mpr hi)
  change (1:ℝ) = truncated (N i) (a i)
  rw [truncated,he,div_self (Nat.cast_ne_zero.mpr (d.pos i).ne')]

variable [Module ℚ (Space S)]

include d hn in
theorem common_ratio (x y : Center S) :
    ∃ (j : ℕ → ℕ) (a b : ℕ → ℤ), Slow S N j ∧
      integers S (den j) * x = integers S a ∧ integers S (den j) * y = integers S b := by
  obtain ⟨k,a,hk,ha⟩ := ratio d hn x
  obtain ⟨l,b,hl,hb⟩ := ratio d hn y
  refine ⟨k+l,digits l * a,digits k * b,hk.add hl,?_,?_⟩
  · rw [den_eq,digits_add,mul_comm (digits k),map_mul,mul_assoc,ha,map_mul]
  rw [den_eq,digits_add,map_mul,mul_assoc,hb,map_mul]

variable [IsLocalRing (Center S)]

def reduceSeq (S : System) [Module ℚ (Space S)] [IsLocalRing (Center S)] :
    (ℕ → ℤ) →+* IsLocalRing.ResidueField (Center S) :=
  (IsLocalRing.residue (Center S)).comp (integers S)

include d hn in
theorem reduceSeq_zero (a : ℕ → ℤ) : reduceSeq S a = 0 ↔ 0 < value (scalarSeq S a) := by
  change IsLocalRing.residue (Center S) (integers S a) = 0 ↔ _
  rw [residue_test d hn]
  exact sub_pos.symm

def exactPrecision : Precision (IsLocalRing.ResidueField (Center S)) S.U N where
  ρ := reduceSeq S
  kill a ha := (reduceSeq_zero d hn a).mpr (by rw [at_depth d ha]; exact one_pos)
  standard a ha m := significant d ((reduceSeq_zero d hn a).mp ha) (Slow.const hn m)
  common x y := by
    obtain ⟨X,rfl⟩ := IsLocalRing.residue_surjective x
    obtain ⟨Y,rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨j,a,b,hj,ha,hb⟩ := common_ratio d hn X Y
    refine ⟨j,a,b,?_,?_,?_,fun c hc =>
      significant d ((reduceSeq_zero d hn c).mp hc) (Slow.precision hn hj)⟩
    · rw [den_eq]
      exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (denominator d hj)
    · exact (map_mul (IsLocalRing.residue (Center S)) _ _).symm.trans
        (congrArg (IsLocalRing.residue (Center S)) ha)
    exact (map_mul (IsLocalRing.residue (Center S)) _ _).symm.trans
      (congrArg (IsLocalRing.residue (Center S)) hb)

def Recovers (K : Type) [Field K] : Prop :=
  ∃ R : Subring K, (∀ x : K, x ∈ R ↔ ∃ y : K, y^2 = 1+8*x^2) ∧
    Nonempty ((R ⧸ infinitesimal R) ≃+* Graviterra.Dyadic.Int2)

include d hn in
theorem recovers : Recovers (IsLocalRing.ResidueField (Center S)) :=
  (exactPrecision d hn).recovery S.cofinal

theorem gaussian_recovery (I : Type) [Fintype I] [Nonempty I]
    (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    let G := Shear.gaussian I u hu
    letI := rational G (regular_int G (Shear.stageShear I u hu) (Shear.regular I u hu))
    letI : IsLocalRing (Center G) := gaussian_local I u hu
    Recovers (IsLocalRing.ResidueField (Center G)) := by
  let G := Shear.gaussian I u hu
  letI := rational G (regular_int G (Shear.stageShear I u hu) (Shear.regular I u hu))
  letI : IsLocalRing (Center G) := gaussian_local I u hu
  exact recovers (gaussian_dyadic I u hu) (depth_diverges I u hu)

#print axioms significant
#print axioms at_depth
#print axioms exactPrecision
#print axioms recovers
#print axioms gaussian_recovery

end Graviterra.Hat.Arithmetic
