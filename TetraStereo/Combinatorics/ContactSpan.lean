import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.Tactic.Choose
import TetraStereo.KernelOnly

/-! # Which projected supports can one signed equation realize?

A witness for each desired word generates a subspace of forced zeroes.
Pass to the quotient by that subspace. Each forbidden lift has nonzero
image precisely when one common functional can avoid all of them.
The ambient vector space need not have finite dimension.

For finitely many integer-valued lifts, even the entire zero pattern
of a real equation can be retained by an integer coefficient vector.
-/

namespace TetraStereo.Combinatorics.ContactSpan

variable {D W V : Type*} [Finite D]

section Field

variable (K : Type*) [Field K] [Infinite K] [AddCommGroup V] [Module K V]

/-- A single functional annihilates a prescribed set while detecting
each of finitely many test vectors exactly when all tests avoid its span. -/
theorem separate (S : Set V) (bad : D → V) :
    (∃ f : V →ₗ[K] K, (∀ x ∈ S, f x = 0) ∧ ∀ d, f (bad d) ≠ 0) ↔
      ∀ d, bad d ∉ Submodule.span K S := by
  constructor
  · rintro ⟨f,h,g⟩ d hd
    have hker : Submodule.span K S ≤ LinearMap.ker f :=
      Submodule.span_le.mpr (fun x hx => LinearMap.mem_ker.mpr (h x hx))
    exact g d (LinearMap.mem_ker.mp (hker hd))
  · intro h
    let P := Submodule.span K S
    have nz (d : D) : P.mkQ (bad d) ≠ 0 :=
      fun eq => h d (Submodule.Quotient.mk_eq_zero P |>.mp eq)
    obtain ⟨a,ha⟩ := Module.exists_dual_forall_apply_ne_zero (K := K)
      (fun d => P.mkQ (bad d)) nz
    refine ⟨a.comp P.mkQ, ?_, ha⟩
    intro x hx
    have z : P.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero P).mpr (Submodule.subset_span hx)
    rw [LinearMap.comp_apply, z, map_zero]

/-- Select one realization of each requested word. The span of the
selected vectors must contain no realization of any other word. -/
def Selection (v : D → V) (decode : D → W) (R : Set W) : Prop :=
  ∃ pick : R → D, (∀ w, decode (pick w) = w.val) ∧
    ∀ d, decode d ∉ R → v d ∉ Submodule.span K (Set.range (fun w => v (pick w)))

/-- Exact recognition by one scalar equation, with no surjectivity
assumption on decoding and no restriction on fiber sizes. -/
theorem support_iff (v : D → V) (decode : D → W) (R : Set W) :
    (∃ f : V →ₗ[K] K, ∀ w, w ∈ R ↔ ∃ d, decode d = w ∧ f (v d) = 0) ↔
      Selection K v decode R := by
  let Bad := {d : D // decode d ∉ R}
  constructor
  · rintro ⟨f,h⟩
    have witnesses (w : R) : ∃ d, decode d = w.val ∧ f (v d) = 0 :=
      (h _).mp w.property
    choose pick hp hz using witnesses
    refine ⟨pick,hp,?_⟩
    have avoid := (separate K (Set.range fun w => v (pick w))
      (fun i : Bad => v i.val)).mp
    have kill : ∀ x ∈ Set.range (fun w => v (pick w)), f x = 0 := by
      rintro _ ⟨w,rfl⟩
      exact hz w
    have good (i : Bad) : f (v i.val) ≠ 0 :=
      fun eq => i.property ((h _).mpr ⟨_,rfl,eq⟩)
    exact fun d hd => avoid ⟨f,kill,good⟩ ⟨d,hd⟩
  · rintro ⟨pick,hp,avoid⟩
    obtain ⟨f,hz,good⟩ := (separate K (Set.range fun w => v (pick w))
      (fun i : Bad => v i.val)).mpr (fun i => avoid i.val i.property)
    refine ⟨f,fun w => ⟨fun hw => ?_,?_⟩⟩
    · exact ⟨pick ⟨w,hw⟩,hp _,hz _ ⟨⟨w,hw⟩,rfl⟩⟩
    · rintro ⟨d,rfl,eq⟩
      exact by_contra fun hd => good ⟨d,hd⟩ eq

end Field

variable {I : Type*} [Fintype I]

/-- Clearing denominators uses a single nonzero multiplier for all coordinates. -/
private theorem clear_denominators (q : I → ℚ) :
    ∃ b : I → ℤ, ∃ m : ℚ, m ≠ 0 ∧ ∀ i, (b i : ℚ) = q i * m := by
  let n := ∏ i, (q i).den
  have nonzero : n ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => (q i).den_nz)
  have divides (i : I) : ∃ k, n = (q i).den * k :=
    Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i)
  choose k hk using divides
  refine ⟨fun i => (q i).num * (k i : ℤ), n, Nat.cast_ne_zero.mpr nonzero, fun i => ?_⟩
  rw [hk i, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num, Int.cast_mul, Int.cast_natCast]

def realLift (v : D → I → ℤ) (d : D) (i : I) : ℝ := v d i

/-- A rational-linear probe of the real scores detects every nonzero
score in the finite list. Apply it to the coefficients and clear the
denominators. All zero and nonzero evaluations are preserved together. -/
theorem integerize (v : D → I → ℤ) (f : (I → ℝ) →ₗ[ℝ] ℝ) :
    ∃ b : I → ℤ, ∀ d, (∑ i, v d i * b i) = 0 ↔ f (realLift v d) = 0 := by
  classical
  let Bad := {d : D // f (realLift v d) ≠ 0}
  obtain ⟨g,hg⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℚ)
    (fun d : Bad => f (realLift v d.val)) (fun d => d.property)
  let unit (i j : I) : ℝ := if j = i then 1 else 0
  let q := fun i => g (f (unit i))
  obtain ⟨b,m,hm,hb⟩ := clear_denominators q
  refine ⟨b, fun d => ?_⟩
  have expand : realLift v d = ∑ i, v d i • unit i := by
    funext j
    simp [Finset.sum_apply, unit, realLift, zsmul_eq_mul, mul_ite]
  have eq : ((∑ i, v d i * b i : ℤ) : ℚ) = g (f (realLift v d)) * m := by
    rw [expand, map_sum, map_sum, Finset.sum_mul, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Int.cast_mul, hb, map_zsmul, map_zsmul, zsmul_eq_mul, mul_assoc]
  rw [← Int.cast_eq_zero (α := ℚ), eq, mul_eq_zero, or_iff_left hm]
  exact ⟨fun h => by_contra fun ne => hg ⟨d,ne⟩ h, fun h => by rw [h, map_zero]⟩

/-- Integer coefficients suffice for integer lifts, in particular sign
vectors. The criterion uses the real span of the selected lifts. -/
theorem integer_support_iff (v : D → I → ℤ) (decode : D → W) (R : Set W) :
    (∃ b : I → ℤ, ∀ w, w ∈ R ↔ ∃ d, decode d = w ∧ (∑ i, v d i * b i) = 0) ↔
      Selection ℝ (realLift v) decode R := by
  rw [← support_iff]
  constructor
  · rintro ⟨b,h⟩
    let f : (I → ℝ) →ₗ[ℝ] ℝ := ∑ i, (b i : ℝ) • LinearMap.proj i
    have eq (d : D) : f (realLift v d) = ((∑ i, v d i * b i : ℤ) : ℝ) := by
      simp [f, LinearMap.sum_apply, realLift, mul_comm]
    refine ⟨f,fun w => ?_⟩
    simp only [eq, Int.cast_eq_zero, h]
  · rintro ⟨f,h⟩
    obtain ⟨b,hb⟩ := integerize v f
    exact ⟨b,fun w => by simp only [hb, h]⟩

assert_kernel_only TetraStereo.Combinatorics.ContactSpan.separate
assert_kernel_only TetraStereo.Combinatorics.ContactSpan.support_iff
assert_kernel_only TetraStereo.Combinatorics.ContactSpan.integerize
assert_kernel_only TetraStereo.Combinatorics.ContactSpan.integer_support_iff

end TetraStereo.Combinatorics.ContactSpan
