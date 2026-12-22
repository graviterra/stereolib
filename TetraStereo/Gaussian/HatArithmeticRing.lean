import TetraStereo.Gaussian.HatArithmeticGaussian
import TetraStereo.Gaussian.HatArithmeticCore
import TetraStereo.Gaussian.HatArithmeticLocal
import TetraStereo.Gaussian.HatArithmeticSpectrum

/-!
# Graviterra — the intrinsic scalar ring and its residue field

Take the actual common center of the two commutant algebras. Its normalized
rank defect has the full interval of values and cuts out its maximal ideal.
Integer sequences enter through a ring homomorphism. Inverting precisely
the slow powers of two suffices to generate the center.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

open Filter Function

variable (S : System) [Module ℚ (Space S)]

abbrev Center := ↥(core (preservers S))

theorem center_ext {x y : Center S} (h : ∀ a, x.val a = y.val a) : x = y :=
  Subtype.ext (LinearMap.ext h)

def package {R : Type} [Ring R] (f : R →+* AddMonoid.End (Space S))
    (h : ∀ a, IsCentral (f a)) : R →+* Center S where
  toFun a := ⟨{ f a with map_smul' := map_rat_smul (f a) },by
    rw [core_mem,preservers_commutant]
    refine ⟨(h a).1,fun T ht => ?_⟩
    exact LinearMap.ext (fun x => ((h a).2 T ht x).symm)⟩
  map_one' := center_ext S fun x => DFunLike.congr_fun (map_one f) x
  map_mul' a b := center_ext S fun x => DFunLike.congr_fun (map_mul f a b) x
  map_zero' := center_ext S fun x => DFunLike.congr_fun (map_zero f) x
  map_add' a b := center_ext S fun x => DFunLike.congr_fun (map_add f a b) x

def integers : (ℕ → ℤ) →+* Center S :=
  package S (scalarSeq S) fun a => ⟨scalarSeq_graph S a,fun _ => scalarSeq_commute S a⟩

theorem integers_apply (a : ℕ → ℤ) (x : Space S) : (integers S a).val x = scalarSeq S a x := rfl

variable {S} {N : ℕ → ℕ} (d : Dyadic S N) (hn : Tendsto N (along S) atTop)

include d hn in
theorem mem_center (T : Module.End ℚ (Space S)) :
    T ∈ core (preservers S) ↔ Fraction N T := by
  rw [core_mem,preservers_commutant]
  change T ∈ (graphs S ∩ (graphs S).centralizer) ↔ _
  rw [(centers d hn).1]
  rfl

include d hn in
lemma represent (x : Center S) : Fraction N x.val := (mem_center d hn x.val).mp x.property

def valuation : Valued (Center S) where
  v x := value x.val
  bounds x := value_bounds d (represent d hn x)
  mul x y := value_mul d (represent d hn x) (represent d hn y)
  add x y := value_add d (represent d hn x) (represent d hn y)
  zero x := (value_one d (represent d hn x)).trans
    ⟨fun h => center_ext S (congrFun h),by rintro rfl; rfl⟩
  unit x := (value_zero d (represent d hn x)).trans (core_unit x).symm

theorem full_interval (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    ∃ x, (valuation d hn).v x = r :=
  ⟨integers S (interpolate N r),all_values d hn hr hr'⟩

include d hn in
theorem center_local : IsLocalRing (Center S) := by
  letI := space_nontrivial S
  exact (valuation d hn).localRing

include d hn in
theorem center_radical [IsLocalRing (Center S)] :
    ¬IsNilpotent (IsLocalRing.maximalIdeal (Center S)) :=
  (valuation d hn).radical_not_nilpotent (full_interval d hn)

include d hn in
theorem residue_test [IsLocalRing (Center S)] (x : Center S) :
    IsLocalRing.residue (Center S) x = 0 ↔ imageRank x.val < 1 := by
  rw [(valuation d hn).residue_zero,(valuation d hn).nil_iff,(valuation d hn).nonunit]
  exact sub_pos

include d in
theorem denominator {j : ℕ → ℕ} (hj : Slow S N j) : IsUnit (integers S (digits j)) :=
  (core_unit _).mpr (slow_bijective d hj)

include d hn in
theorem ratio (x : Center S) :
    ∃ (j : ℕ → ℕ) (a : ℕ → ℤ), Slow S N j ∧ integers S (digits j) * x = integers S a := by
  obtain ⟨j,a,hj,he⟩ := represent d hn x
  exact ⟨j,a,hj,center_ext S he⟩

#print axioms integers_apply
#print axioms mem_center
#print axioms valuation
#print axioms full_interval
#print axioms center_local
#print axioms center_radical
#print axioms residue_test
#print axioms ratio

end Graviterra.Hat.Arithmetic
