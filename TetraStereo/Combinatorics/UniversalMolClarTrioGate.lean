import TetraStereo.Combinatorics.UniversalMolClarTrioIndependent
import TetraStereo.Combinatorics.UniversalMolClarFourGate
import TetraStereo.Combinatorics.UniversalMolClarProductWedge

/-! # The physical Z, X and tilted complex bases
Axes are labelled by y mod 3 on the right, and y+1 mod 3 on the
left. All bras are in the original oriented-singlet convention.
-/
namespace TetraStereo.Clar.Trio
open Finset Matching Product
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} {E : I → I → Prop}

def shade (c : Chart E) : Sites I → Axis := Sum.elim (left c) (right c)
def factor (p : Axis) := Four.scaleAt (p == 2) (p == 1)
def raw (p : Axis) (x b : Bool) := Four.embed (spin p x b)
def gate (p : Axis) (x b : Bool) := factor p * raw p x b

theorem same (p : Axis) : Four.direction (p == 2) (p == 1) = slope p := by
  fin_cases p <;> rfl

theorem orthogonal (p : Axis) (x y : Bool) :
    ∑ b, conj (gate p x b) * gate p y b = if x = y then 1 else 0 := by
  have t := Four.orthogonal (p == 2) (p == 1) x y
  unfold Four.gate at t
  rw [same] at t
  exact t

def setting (c : Chart E) (z : Bits I) : Row (Sites I) :=
  fun i => gate (shade c i) (z i)

theorem physical_basis (c : Chart E) : Basis (setting c) :=
  ⟨fun _ _ => rfl,fun i => orthogonal (shade c i)⟩

def unscaled (c : Chart E) (z : Bits I) : Row (Sites I) :=
  fun i => raw (shade c i) (z i)

theorem local_link (c : Chart E) (z : Bits I) (i j : I) (h : E i j) :
    wedge (unscaled c z (.inl j)) (unscaled c z (.inr i)) = edge c z i j := by
  rw [edge,bond,if_neg (different c h),Four.sub,Four.mul,Four.mul]
  rfl

variable [Fintype I]
def prefactor (c : Chart E) := (∏ i, factor (shade c i)) * Quantum.Dimer.d ^ Fintype.card I

theorem prefactor_ne (c : Chart E) : prefactor c ≠ 0 :=
  mul_ne_zero (prod_ne_zero_iff.mpr fun _ _ => Four.scale_ne _ _) (pow_ne_zero _ Quantum.Dimer.d_ne)

theorem bond_outcome (c : Chart E) (z : Bits I) (P : Drawing E) :
    dot (setting c z) (Bonds.bond P.val) =
      prefactor c * Oblique.pattern (edge c z) P.val := by
  change dot (multiply (fun i => factor (shade c i)) (unscaled c z)) _ = _
  rw [scaled,antisymmetric,prefactor,Oblique.pattern,mul_assoc]
  exact congrArg ((∏ i, factor (shade c i)) * ·) (congrArg (Quantum.Dimer.d ^ Fintype.card I * ·)
    (prod_congr rfl fun i _ => local_link c z i _ (P.property i)))

assert_kernel_only physical_basis
assert_kernel_only bond_outcome
end
end TetraStereo.Clar.Trio
