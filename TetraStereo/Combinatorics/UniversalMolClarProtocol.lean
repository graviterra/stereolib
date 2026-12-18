import TetraStereo.Combinatorics.UniversalMolClarFourTomography

/-! # From ordered-product rank to one-setting tomography

No reality, purity, or common ensemble length assumption enters the
identification theorem. The same setting works on every finite chart.
-/
namespace TetraStereo.Clar.Protocol
open Finset Quantum Support Matching Inertia
open Four (Pair vectorize probe vectorize_injective ordered mono_term observation)
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop}
  {r s : ℕ} {A : Ens (Bits I) r} {B : Ens (Bits I) s}

structure Scheme (E : I → I → Prop) where
  setting : Bits I → Product.Row (Sites I)
  edge : Bits I → I → I → ℂ
  prefactor : ℂ
  prefactor_ne : prefactor ≠ 0
  physical : Product.Basis setting
  bond_outcome : ∀ z (P : Drawing E),
    Product.dot (setting z) (Bonds.bond P.val) = prefactor * Oblique.pattern (edge z) P.val
  full : ∀ x : Pair E → ℂ, (∀ z, ∑ d, x d * ordered (edge z) d = 0) → x = 0

open Scheme
def projection (c : Scheme E) (z : Bits I) := Product.effect (setting c z)
def test (c : Scheme E) (z : Bits I) := Oblique.pairing (probe E (projection c z))

theorem coeffs (c : Scheme E) (z : Bits I) (d : Pair E) :
    probe E (projection c z) d = (conj (prefactor c) * prefactor c) * ordered (edge c z) d := by
  rw [probe,vectorize,pull,projection,Product.form_effect,Product.code,Product.code,
    bond_outcome c z d.2,bond_outcome c z d.1,
    ordered,mono_term,mono_term,map_mul]
  ring

theorem separates (c : Scheme E) (x : Pair E → ℂ) (zero : ∀ z, test c z x = 0) :
    x = 0 := by
  apply c.full x
  intro z
  have n : conj (prefactor c) * prefactor c ≠ 0 := by simp [prefactor_ne c]
  apply mul_left_cancel₀ n
  rw [mul_zero,←zero z,mul_sum]
  change _ = ∑ d, x d * probe E (projection c z) d
  exact sum_congr rfl fun d _ => by rw [coeffs,mul_left_comm]

theorem identify (c : Scheme E) (a : Drawn E A) (b : Drawn E B)
    (obs : ∀ z, read A (projection c z) = read B (projection c z)) :
    gram A = gram B := by
  obtain ⟨V,rfl⟩ := Product.encode_iff.mp a
  obtain ⟨U,rfl⟩ := Product.encode_iff.mp b
  have eq : vectorize (gram V) - vectorize (gram U) = 0 := by
    apply separates c
    intro z
    rw [test,map_sub,observation,observation,obs,sub_self]
  rw [state_encode,state_encode,vectorize_injective (sub_eq_zero.mp eq)]

def frequency (c : Scheme E) (A : Ens (Bits I) r) (z : Bits I) :=
  ∑ j, Complex.normSq (Product.dot (setting c z) (ket A j))

theorem frequency_eq (c : Scheme E) (A : Ens (Bits I) r) (z : Bits I) :
    read A (projection c z) = (frequency c A z : ℂ) := Product.read_effect _ _

theorem tomography (c : Scheme E) (a : Drawn E A) (b : Drawn E B) :
    frequency c A = frequency c B ↔ gram A = gram B := by
  constructor
  · intro h
    exact identify c a b (fun z => by rw [frequency_eq,frequency_eq,h])
  intro h
  funext z
  apply Complex.ofReal_injective
  rw [←frequency_eq,←frequency_eq,Quantum.read,Quantum.read,h]

theorem singlets [DecidableEq I] (k : Chart E) (c : Scheme E) (a : Drawn E A) (b : TotalSinglet B)
    (z : SameZ A B) (eq : frequency c A = frequency c B) : gram A = gram B :=
  (tomography c a (a.confine k b z)).mp eq

theorem unrestricted [DecidableEq I] (k : Chart E) (c : Scheme E) (a : Drawn E A)
    (z : SameZ A B) (x : SameX A B) (eq : frequency c A = frequency c B) :
    gram A = gram B := (tomography c a (a.confine_x k z x)).mp eq

assert_kernel_only separates
assert_kernel_only identify
assert_kernel_only tomography
assert_kernel_only singlets
assert_kernel_only unrestricted
end
end TetraStereo.Clar.Protocol
