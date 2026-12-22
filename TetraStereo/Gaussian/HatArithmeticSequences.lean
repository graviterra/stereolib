import TetraStereo.Gaussian.HatArithmeticLocalization
import TetraStereo.Gaussian.HatArithmeticOrdinary
import TetraStereo.Gaussian.HatArithmeticRecovery

/-!
# Graviterra — the dyadic sequence model of the arithmetic center

Work before taking the ultrafilter quotient. Allow sublinear powers
of two as denominators in sequences of ordinary dyadic numbers. A
numerator is evaluated through its compatible residues at stage depth.
The action is onto the actual scalar center.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Sequences

open Function Filter Graviterra.Dyadic
open scoped Topology

def includeSeq : (ℕ → Int2) →+* (ℕ → Field2) :=
  Pi.ringHom fun i =>
    (algebraMap Int2 Field2).comp (Pi.evalRingHom (fun _ : ℕ => Int2) i)

theorem includeSeq_inj : Injective includeSeq := fun _ _ h =>
  funext fun i => IsFractionRing.injective Int2 Field2 (congrFun h i)

def asIntegral (a : ℕ → ℤ) : ℕ → Int2 := fun i => a i

lemma asIntegral_mul (a b : ℕ → ℤ) : asIntegral (a*b) = asIntegral a * asIntegral b := by
  funext i
  simp only [asIntegral,Pi.mul_apply,Int.cast_mul]

def denominators (S : System) (N : ℕ → ℕ) : Submonoid (ℕ → Int2) where
  carrier := {s | ∃ j, Slow S N j ∧ asIntegral (digits j) = s}
  one_mem' := by
    refine ⟨fun _ => 0,?_,?_⟩
    · simpa only [Slow,Nat.cast_zero,zero_div] using
        (tendsto_const_nhds (x := (0:ℝ)) (f := along S))
    funext i
    simp [asIntegral,digits]
  mul_mem' := by
    rintro _ _ ⟨j,hj,rfl⟩ ⟨k,hk,rfl⟩
    exact ⟨j+k,hj.add hk,by rw [digits_add,asIntegral_mul]⟩

abbrev moderate (S : System) (N : ℕ → ℕ) := boundedFractions includeSeq (denominators S N)

def clears (x : ℕ → Field2) (j : ℕ → ℕ) (a : ℕ → Int2) :=
  ∀ i, (2:Field2)^j i * x i = algebraMap Int2 Field2 (a i)

lemma include_power (j : ℕ → ℕ) (i : ℕ) :
    includeSeq (asIntegral (digits j)) i = (2:Field2)^j i := by
  change algebraMap Int2 Field2 (↑(digits j i)) = _
  rw [← den_eq,den,map_intCast,Int.cast_pow,Int.cast_ofNat]

lemma clears_iff (x : ℕ → Field2) (j : ℕ → ℕ) (a : ℕ → Int2) :
    clears x j a ↔ includeSeq (asIntegral (digits j)) * x = includeSeq a := by
  rw [funext_iff]
  simp only [Pi.mul_apply,include_power]
  rfl

theorem moderate_iff {S : System} {N : ℕ → ℕ} (x : ℕ → Field2) :
    x ∈ moderate S N ↔ ∃ j a, Slow S N j ∧ clears x j a := by
  constructor
  · rintro ⟨_,⟨j,hj,rfl⟩,a,ha⟩
    exact ⟨j,a,hj,(clears_iff x j a).mpr ha⟩
  rintro ⟨j,a,hj,ha⟩
  exact ⟨_,⟨j,hj,rfl⟩,a,(clears_iff x j a).mp ha⟩

theorem ambient_unit {S : System} {N : ℕ → ℕ} (s : ℕ → Int2) (hs : s ∈ denominators S N) :
    IsUnit (includeSeq s) := by
  obtain ⟨j,_,rfl⟩ := hs
  have h2 : (2:Field2) ≠ 0 := by
    have h := (IsFractionRing.injective Int2 Field2).ne (by norm_num : (2:Int2) ≠ 0)
    rwa [map_ofNat,map_zero] at h
  apply isUnit_iff_exists_inv.mpr
  refine ⟨fun i => ((2:Field2)^j i)⁻¹,?_⟩
  funext i
  rw [Pi.mul_apply,include_power,Pi.one_apply]
  exact mul_inv_cancel₀ (pow_ne_zero _ h2)

variable {S : System} {N : ℕ → ℕ} (d : Dyadic S N) (hn : Tendsto N (along S) atTop)

def sample (N : ℕ → ℕ) (a : ℕ → Int2) : ℕ → ℤ := fun i => (ev (N i) (a i)).val

def stageSeq : (ℕ → Int2) →+* Operators S :=
  Pi.ringHom fun i => (residueMap
    (show ((2^(N i) : ℕ) : AddMonoid.End (S.V i)) = 0 from AddMonoidHom.ext (d.free i).killed)).comp
      ((ev (N i)).comp (Pi.evalRingHom (fun _ : ℕ => Int2) i))

theorem sampled (a : ℕ → Int2) :
    liftEnd S (stageSeq d a) = scalarSeq S (sample N a) := by
  apply congrArg (liftEnd S)
  funext i
  apply AddMonoidHom.ext
  intro x
  change (ev (N i) (a i)).val • x = ((ev (N i) (a i)).val : ℤ) • x
  exact (natCast_zsmul x _).symm

theorem on_integers (a : ℕ → ℤ) :
    liftEnd S (stageSeq d (asIntegral a)) = scalarSeq S a := by
  apply congrArg (liftEnd S)
  funext i
  let h := (show ((2^(N i) : ℕ) : AddMonoid.End (S.V i)) = 0 from AddMonoidHom.ext (d.free i).killed)
  change residueMap h (ev (N i) (↑(a i))) = (a i : AddMonoid.End (S.V i))
  rw [map_intCast,map_intCast]

variable [Module ℚ (Space S)]

def integralAction : (ℕ → Int2) →+* Center S :=
  package S ((liftEnd S).comp (stageSeq d)) fun a => by
    rw [RingHom.comp_apply,sampled]
    exact ⟨scalarSeq_graph S _,fun _ => scalarSeq_commute S _⟩

theorem integral_eq (a : ℕ → ℤ) :
    integralAction d (asIntegral a) = integers S a :=
  center_ext S fun x => DFunLike.congr_fun (on_integers d a) x

def model : Presentation includeSeq (denominators S N) (Center S) where
  inj := includeSeq_inj
  ambient := ambient_unit
  f := integralAction d
  unit s hs := by
    obtain ⟨j,hj,rfl⟩ := hs
    rw [integral_eq]
    exact denominator d hj
  clear z := by
    obtain ⟨j,a,hj,ha⟩ := ratio d hn z
    exact ⟨_,⟨j,hj,rfl⟩,asIntegral a,by rw [integral_eq,integral_eq,ha]⟩

#print axioms moderate_iff
#print axioms sampled
#print axioms integral_eq
#print axioms model

end Graviterra.Hat.Arithmetic.Sequences
