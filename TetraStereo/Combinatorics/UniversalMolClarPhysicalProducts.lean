import TetraStereo.Combinatorics.UniversalMolClarPhysicalRepresentation

/-! # The full real product experiment in laboratory coordinates

Equality of the X/Z tables means equality for arbitrary real product
bras and even for products of arbitrary complex symmetric matrices.
These equivalences require no promise on the states.
-/
namespace TetraStereo.Clar.Physical
open Finset Quantum Product
open scoped Classical ComplexConjugate
noncomputable section

def Local (M : Obs Bool) := ∃ a z : Bool, M = projector (bra a z)

theorem local_span {M : Obs Bool} (u : Quantum.Sym M) : Span Local M := by
  have e : M =
      Quantum.scaled (M false false) (projector (bra false false)) +
      Quantum.scaled (M true true) (projector (bra false true)) +
      (Quantum.scaled (M false true) (projector (bra true false)) +
       Quantum.scaled (-M false true) (projector (bra true true))) := by
    funext i j
    unfold Quantum.Sym at u
    cases i <;> cases j <;> norm_num [Quantum.scaled,projector,bra,Dimer.d_sq,u] <;> ring
  rw [e]
  exact .add (.add (.smul _ (.atom ⟨_,_,rfl⟩)) (.smul _ (.atom ⟨_,_,rfl⟩)))
    (.add (.smul _ (.atom ⟨_,_,rfl⟩)) (.smul _ (.atom ⟨_,_,rfl⟩)))

variable {I : Type*}

theorem setting_real (a z : Bits I) : IsReal (setting a z) := by
  intro i b
  simp only [setting,bra]
  split_ifs <;> simp

theorem lab_real {W : Row (Sites I)} (h : IsReal W) : IsReal (lab W) := by
  intro i b
  cases i <;> cases b <;> simp [lab,h _ _]

variable [Fintype I] [DecidableEq I] {r s : ℕ} {A : Ens (Bits I) r} {B : Ens (Bits I) s}

theorem symmetric_iff : Tables A B ↔
    ∀ M : Sites I → Obs Bool, (∀ i, Quantum.Sym (M i)) → read A (tens M) = read B (tens M) := by
  constructor
  · intro h M u
    apply Span.equal (tens_span M (P := fun _ => Local) (fun i => local_span (u i)))
    rintro _ ⟨N,v,rfl⟩
    unfold Local at v
    choose a z eq using v
    have e := h a z
    rw [effect_tens] at e
    rw [show N = fun i => projector (setting a z i) from funext eq]
    exact e
  · intro h a z
    rw [effect_tens]
    apply h
    intro i
    rw [Quantum.Sym,projector,projector,setting_real,setting_real,mul_comm]

theorem real_iff : Tables A B ↔
    ∀ W, IsReal W → read A (effect W) = read B (effect W) := by
  constructor
  · intro h W p
    rw [effect_tens]
    apply symmetric_iff.mp h
    intro i
    rw [Quantum.Sym,projector,projector,p,p,mul_comm]
  · exact fun h a z => h _ (setting_real a z)

theorem real_read (A : Ens (Bits I) r) {W : Row (Sites I)} (h : IsReal W) :
    read A (effect W) = (Product.probability (lab W) (portrait A) : ℂ) := by
  have u := lab_born (lab_real h) (thin A) (corners A)
  rw [lab_lab] at u
  exact Eq.trans (read_inst A _) u

assert_kernel_only symmetric_iff
assert_kernel_only real_iff
assert_kernel_only real_read
end
end TetraStereo.Clar.Physical
