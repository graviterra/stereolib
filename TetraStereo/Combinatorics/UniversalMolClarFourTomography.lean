import TetraStereo.Combinatorics.UniversalMolClarFourGate
import TetraStereo.Combinatorics.UniversalMolClarObliqueSelect

/-! # One product setting identifies the full complex matching density

No reality, purity, or common ensemble length assumption enters the
identification theorem. The same setting works on every finite chart.
-/
namespace TetraStereo.Clar.Four
open Finset Quantum Support Matching Inertia
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop}
  {r s : ℕ} {A : Ens (Bits I) r} {B : Ens (Bits I) s}

def projection (c : Chart E) (z : Bits I) := Product.effect (setting c z)
def prefactor (c : Chart E) := (∏ i, unit c i) * Dimer.d ^ Fintype.card I
theorem prefactor_ne (c : Chart E) : prefactor c ≠ 0 :=
  mul_ne_zero (prod_ne_zero_iff.mpr fun _ _ => scale_ne _ _) (pow_ne_zero _ Dimer.d_ne)

def vectorize (X : Obs (Drawing E)) (d : Pair E) := X d.2 d.1
def probe (E : I → I → Prop) (O : Obs (Bits I)) := vectorize (pull (Product.code E) O)
def test (c : Chart E) (z : Bits I) := Oblique.pairing (probe E (projection c z))

theorem coeffs (c : Chart E) (z : Bits I) (d : Pair E) :
    probe E (projection c z) d = (conj (prefactor c) * prefactor c) * ordered (edge c z) d := by
  rw [probe,vectorize,pull,projection,Product.form_effect,Product.code,Product.code,bond_outcome,bond_outcome,
    ordered,mono_term,mono_term,prefactor,map_mul]
  ring

theorem separates (c : Chart E) (x : Pair E → ℂ) (zero : ∀ z, test c z x = 0) :
    x = 0 := by
  apply full c
  intro z
  have n : conj (prefactor c) * prefactor c ≠ 0 := by simp [prefactor_ne c]
  apply mul_left_cancel₀ n
  rw [mul_zero,←zero z,mul_sum]
  change _ = ∑ d, x d * probe E (projection c z) d
  exact sum_congr rfl fun d _ => by rw [coeffs,mul_left_comm]

theorem observation (V : Ens (Drawing E) r) (O : Obs (Bits I)) :
    Oblique.pairing (probe E O) (vectorize (gram V)) = read (encode (Product.code E) V) O := by
  rw [compress,Quantum.read,Quantum.pair]
  change ∑ d : Pair E, gram V d.2 d.1 * pull (Product.code E) O d.2 d.1 = _
  rw [Fintype.sum_prod_type,sum_comm]

omit [Fintype I] in
theorem vectorize_injective : Function.Injective (vectorize (E := E)) := by
  intro X Y h
  exact funext fun i => funext fun j => congrFun h (j,i)

theorem identify (c : Chart E) (a : Drawn E A) (b : Drawn E B)
    (obs : ∀ z, read A (projection c z) = read B (projection c z)) :
    gram A = gram B := by
  obtain ⟨V,rfl⟩ := Product.encode_iff.mp a
  obtain ⟨U,rfl⟩ := Product.encode_iff.mp b
  have eq : vectorize (gram V) - vectorize (gram U) = 0 := by
    apply separates c
    intro z
    rw [test,map_sub,observation,observation,obs,sub_self]
  rw [state_encode,state_encode,vectorize_injective (sub_eq_zero.mp eq)]

def frequency (c : Chart E) (A : Ens (Bits I) r) (z : Bits I) :=
  ∑ j, Complex.normSq (Product.dot (setting c z) (ket A j))

theorem frequency_eq (c : Chart E) (A : Ens (Bits I) r) (z : Bits I) :
    read A (projection c z) = (frequency c A z : ℂ) := Product.read_effect _ _

theorem tomography (c : Chart E) (a : Drawn E A) (b : Drawn E B) :
    frequency c A = frequency c B ↔ gram A = gram B := by
  constructor
  · intro h
    exact identify c a b (fun z => by rw [frequency_eq,frequency_eq,h])
  intro h
  funext z
  apply Complex.ofReal_injective
  rw [←frequency_eq,←frequency_eq,Quantum.read,Quantum.read,h]

theorem singlets [DecidableEq I] (c : Chart E) (a : Drawn E A) (b : TotalSinglet B)
    (z : SameZ A B) (eq : frequency c A = frequency c B) : gram A = gram B :=
  (tomography c a (a.confine c b z)).mp eq

theorem unrestricted [DecidableEq I] (c : Chart E) (a : Drawn E A)
    (z : SameZ A B) (x : SameX A B) (eq : frequency c A = frequency c B) :
    gram A = gram B := (tomography c a (a.confine_x c z x)).mp eq

assert_kernel_only separates
assert_kernel_only identify
assert_kernel_only tomography
assert_kernel_only singlets
assert_kernel_only unrestricted
end
end TetraStereo.Clar.Four
