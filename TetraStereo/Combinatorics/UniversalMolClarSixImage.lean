import TetraStereo.Combinatorics.UniversalMolClarSixGauge
import TetraStereo.Combinatorics.UniversalMolClarSixRows
import TetraStereo.Combinatorics.UniversalMolClarStripeData

/-! # Intensity polynomials of physical ensembles -/
namespace TetraStereo.Clar.Six
open Finset Quantum MvPolynomial
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {E : I → I → Prop} {r s : ℕ}
  {A : Ens (Bits I) r} {B : Ens (Bits I) s}

def amplitude (A : Ens (Bits I) r) (j : Fin r) := Quantum.chart (ket (stored A) j)
def portrait (A : Ens (Bits I) r) := Stripe.raw (amplitude A)

theorem amplitude_bits (A : Ens (Bits I) r) (j : Fin r) :
    Matching.outcomes (amplitude A j) = Support.convert (ket A j) := by
  rw [←stored_ket]
  exact funext (chart_corner _)

theorem amplitude_drawn (h : Support.Drawn E A) (j : Fin r) :
    BondSpace E (amplitude A j) := by
  apply (Matching.outcomes_iff (amplitude A j) (chart_thin _)).mp
  rw [amplitude_bits]
  exact Support.stored_iff.mp (Support.drawn_iff.mp h j)

theorem portrait_generated (h : Support.Drawn E A) :
    Columns.Generated E (portrait A) :=
  Columns.in_span _ (amplitude_drawn h)

theorem portrait_z (A : Ens (Bits I) r) (z : Bits I) :
    eval (pt z) (portrait A) = Inertia.gram A (Bonds.flipped z) (Bonds.flipped z) := by
  rw [portrait,Stripe.raw_eval _ _ (realGrid (point_grid _)),Support.row_mass]
  have e (j : Fin r) : eval (pt z) (amplitude A j) = Support.convert (ket A j) z :=
    congrFun (amplitude_bits A j) z
  simp only [e,Support.convert_norm,ket]

theorem portrait_grid (A : Ens (Bits I) r) (y : Sites I → ℂ) (hy : RealTarget.OnGrid y) :
    eval y (portrait A) = read (stored A) (tens (proj ∘ y)) := by
  rw [portrait,Stripe.raw,Columns.real_eval _ _ (realGrid hy),read_proj]
  simp only [Columns.response,minus,one_mul,amplitude]

def Products (A : Ens (Bits I) r) (B : Ens (Bits I) s) :=
  ∀ M : Sites I → Obs Bool, (∀ i, Quantum.Sym (M i)) → read A (tens M) = read B (tens M)

theorem products_iff : Products A B ↔
    ∀ w, RealWord w → read A (matrix w) = read B (matrix w) := by
  constructor
  · intro h w a
    apply h
    intro j
    have ne := a j
    cases e : w j <;> simp_all [Quantum.Sym,pauli,Inertia.entry]
  intro h
  apply sym_eq
  simpa only [←Complex.ofReal_inj,moments] using h

theorem products_grid : Products A B ↔ ∀ y, RealTarget.OnGrid y →
    eval y (portrait A) = eval y (portrait B) := by
  rw [products_iff,←real_moments,grid_iff]
  exact forall_congr' fun y => forall_congr' fun h => by rw [portrait_grid A _ h,portrait_grid B _ h]

theorem products_of_equal (h : portrait A = portrait B) : Products A B :=
  products_grid.mpr fun _ _ => by rw [h]

assert_kernel_only portrait_generated
assert_kernel_only portrait_grid
assert_kernel_only products_grid
end
end TetraStereo.Clar.Six
