import TetraStereo.Combinatorics.UniversalMolClarPhysicalResidual

/-! # Testing any proposed supplement on two pure standards

With one lost real direction, a proposed supplement to all Z
outcomes works for every mixture exactly when it distinguishes
the two normalized pure states of the repeated binary column.
The supplement may include any number of real product tests.
-/
namespace TetraStereo.Clar.Physical
open Quantum Product Matching
open scoped Classical ComplexConjugate
noncomputable section

variable {I T : Type*} [Fintype I] [DecidableEq I] {E : I → I → Prop}
  {P Q R S : Drawing E}

def Supplement (E : I → I → Prop) (L : T → Obs (Bits I)) :=
  ∀ (r s) (A : Ens (Bits I) r) (B : Ens (Bits I) s),
    Support.Drawn E A → read A eye = 1 → Support.Drawn E B → read B eye = 1 →
    SameZ A B → (∀ i, read A (L i) = read B (L i)) → Tables A B

def Refines (M : Obs (Bits I)) :=
  ∃ F : Poly (Sites I) →ₗ[ℝ] ℝ, ∀ r (A : Ens (Bits I) r), read A M = (F (portrait A) : ℂ)

theorem refines_product {W : Row (Sites I)} (h : IsReal W) : Refines (effect W) :=
  ⟨Product.probability (lab W),fun _ A => real_read A h⟩

theorem refines_marginal (S : Finset (Sites I)) (a z : Bits I) : Refines (marginal S a z) :=
  ⟨partialLaw S a z,fun _ A => partial_read A S a z⟩

theorem refines_joint (a z : Bits I) : Refines (effect (setting a z)) :=
  refines_product (setting_real a z)

theorem Refines.transfer {M : Obs (Bits I)} (h : Refines M)
    {r s u v} {A : Ens (Bits I) r} {B : Ens (Bits I) s} {V : Ens (Bits I) u} {W : Ens (Bits I) v}
    {c : ℝ} (l : portrait A - portrait B = c • (portrait V - portrait W)) :
    read A M - read B M = (c:ℂ) * (read V M - read W M) := by
  obtain ⟨F,d⟩ := h
  rw [d,d,d,d,←Complex.ofReal_sub,←Complex.ofReal_sub,←map_sub,←map_sub,l,map_smul,smul_eq_mul,
    Complex.ofReal_mul]

theorem collision.not_tables (f : collision P Q R S) (n : duo P Q ≠ duo R S) :
    ¬Tables (vector (state P Q R S)) (vector (state R S P Q)) := by
  obtain ⟨i,j,m⟩ := f.distinct n
  exact fun t => m false true (t _ _)

theorem standard (loss : SingleLoss (duo P Q) (duo R S)) {L : T → Obs (Bits I)}
    (h : ∀ i, Refines (L i)) :
    Supplement E L ↔
      ∃ i, read (vector (state P Q R S)) (L i) ≠ read (vector (state R S P Q)) (L i) := by
  have f : collision P Q R S := loss.same
  have g : collision R S P Q := Eq.symm f
  have n := f.not_tables loss.ne
  constructor
  · intro ok
    by_contra! k
    exact n (ok _ _ _ _ (drawn_state ..) f.unit (drawn_state ..) g.unit f.same k)
  rintro ⟨i,sep⟩ _ _ A B ha ma hb mb z k
  obtain ⟨c,d⟩ := relative_line loss ha ma hb mb z
    (drawn_state ..) f.unit (drawn_state ..) g.unit f.same n
  have p := (h i).transfer d
  rw [k,sub_self,eq_comm,mul_eq_zero,or_iff_left (sub_ne_zero.mpr sep),Complex.ofReal_eq_zero] at p
  rw [p,zero_smul,sub_eq_zero] at d
  exact all_events.mpr fun _ => by rw [d]

assert_kernel_only refines_product
assert_kernel_only refines_marginal
assert_kernel_only Refines.transfer
assert_kernel_only standard
end
end TetraStereo.Clar.Physical
