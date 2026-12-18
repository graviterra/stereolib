import TetraStereo.Combinatorics.UniversalMolClarPhysicalDichotomy

/-! # Statistics of arbitrary mixtures after the computational data agree

With one lost direction all differences of normalized physical
measurements are proportional to those of the two pure standards.
Hence the two-X optimum can be calibrated by a single edge outcome.
-/
namespace TetraStereo.Clar.Physical
open Finset Quantum Product Inertia Letter Matching
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {E : I → I → Prop}
  {P Q R S : Drawing E} {r s u v : ℕ} {A : Ens (Bits I) r} {B : Ens (Bits I) s}
  {V : Ens (Bits I) u} {W : Ens (Bits I) v} {i j : Sites I} {c d : ℝ}

def Ratio (A : Ens (Bits I) r) (B : Ens (Bits I) s)
    (V : Ens (Bits I) u) (W : Ens (Bits I) v) (c : ℝ) :=
  ∀ M, Refines M → contrast A B M = (c:ℂ) * contrast V W M

theorem Ratio.norm (p : Ratio A B V W c) {M} (h : Refines M) :
    ‖contrast A B M‖ = |c| * ‖contrast V W M‖ := by
  rw [p _ h,norm_mul,Complex.norm_real,Real.norm_eq_abs]

theorem Ratio.variation (p : Ratio A B V W c) (a : Bits I) :
    variation A B a = |c| * variation V W a := by
  rw [Physical.variation,Physical.variation,←mul_div_assoc,mul_sum]
  exact congrArg (· / 2) (sum_congr rfl fun x _ => p.norm (refines_joint a x))

theorem Ratio.sharp (p : Ratio A B V W c) (g : Sharp V W i j d) :
    Sharp A B i j (|c| * d) := by
  obtain ⟨a,b,f,k,n,l,m⟩ := g
  exact ⟨a,b,f,k,n,l,by rw [p.norm (refines_pauli (pulse_real _ _ _ _)),m,mul_left_comm]⟩

theorem ratio (loss : SingleLoss (duo P Q) (duo R S))
    (ha : Support.Drawn E A) (ma : read A eye = 1)
    (hb : Support.Drawn E B) (mb : read B eye = 1) (z : SameZ A B) :
    ∃ c, Ratio A B (ray P Q R S) (ray R S P Q) c := calibrate loss ha ma hb mb z

theorem Ratio.units {k l : I} (p : Ratio A B (ray P Q R S) (ray R S P Q) c)
    (f : collision P Q R S) (m : used P Q k l) (n : ¬used R S k l) :
    |c| * Star.overlap P.val Q.val = 4 * Star.count P.val Q.val * ‖reference A B k l‖ := by
  have g : Refines (edgeTest k l false true) := refines_joint _ _
  have e : ‖reference A B k l‖ = |c| * ‖reference (vector (state P Q R S))
      (vector (state R S P Q)) k l‖ := p.norm g
  rw [e,calibrate_edge f m n,power_norm,Star.overlap_count,pow_add]
  ring_nf

theorem all_settings {k l : I}
    (loss : SingleLoss (duo P Q) (duo R S)) (m : used P Q k l) (n : ¬used R S k l)
    (ha : Support.Drawn E A) (ma : read A eye = 1)
    (hb : Support.Drawn E B) (mb : read B eye = 1) (z : SameZ A B) (h : i ≠ j) :
    let d := 4 * Star.count P.val Q.val * ‖reference A B k l‖
    variation A B (xmask i j) = 0 ∨ (variation A B (xmask i j) = d ∧ Sharp A B i j d) := by
  have f : collision P Q R S := loss.same
  obtain ⟨c,p⟩ := ratio loss ha ma hb mb z
  dsimp only
  rw [←p.units f m n,p.variation]
  rcases f.dichotomy h with r|⟨r,t⟩
  · exact .inl (by rw [r,mul_zero])
  exact .inr ⟨by rw [r],p.sharp t⟩

theorem all_paulis {k l : I}
    (loss : SingleLoss (duo P Q) (duo R S)) (m : used P Q k l) (n : ¬used R S k l)
    (ha : Support.Drawn E A) (ma : read A eye = 1)
    (hb : Support.Drawn E B) (mb : read B eye = 1) (z : SameZ A B)
    {w : Quantum.Word (Sites I)} (g : ∀ i, w i ≠ Y) :
    ‖contrast A B (matrix w)‖ ≤ 2 * (4 * Star.count P.val Q.val * ‖reference A B k l‖) := by
  have f : collision P Q R S := loss.same
  obtain ⟨c,p⟩ := ratio loss ha ma hb mb z
  rw [p.norm (refines_pauli g),←p.units f m n,mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (f.pauli_le g) (abs_nonneg _)

assert_kernel_only Ratio.units
assert_kernel_only all_settings
assert_kernel_only all_paulis
end
end TetraStereo.Clar.Physical
