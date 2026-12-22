import TetraStereo.Gaussian.HatLength
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Graviterra — lifting finite endomorphisms to the function quotient

A sequence of endomorphisms acts on the function model. A kernel of
negligible logarithmic size gives an honest automorphism of the quotient.
Polynomial evaluation over the integers commutes with the construction.
-/

noncomputable section
namespace Graviterra.Hat

open Filter Function Polynomial Set
open scoped Topology

variable (S : System)

/-- The canonical integer algebra, fixing the additive-group projection
used for the quotient in the endomorphism ring. -/
instance endIntAlgebra : Algebra ℤ (AddMonoid.End (Space S)) :=
  Ring.toIntAlgebra (AddMonoid.End (Space S))

abbrev Operators := (n : ℕ) → AddMonoid.End (S.V n)

def operate (T : Operators S) : AddMonoid.End (Raw S) where
  toFun f n w := T n (f n w)
  map_zero' := by ext n w; exact map_zero _
  map_add' f g := by ext n w; exact map_add _ _ _

def descend (T : Operators S) : AddMonoid.End (Space S) :=
  QuotientAddGroup.lift (noise S) ((realize S).comp (operate S T)) (by
    intro f hf
    exact (realizes_zero S _).mpr (Tiny.observe hf (fun n x y he => congrArg (T n) he)))

lemma descend_apply (T : Operators S) (f : Raw S) :
    descend S T (realize S f) = realize S (operate S T f) := rfl

def liftEnd : Operators S →+* AddMonoid.End (Space S) where
  toFun := descend S
  map_zero' := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨f,rfl⟩ := onto S x
    exact map_zero (realize S)
  map_one' := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨f,rfl⟩ := onto S x
    rfl
  map_add' T U := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨f,rfl⟩ := onto S x
    exact map_add (realize S) (operate S T f) (operate S U f)
  map_mul' T U := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨f,rfl⟩ := onto S x
    rfl

theorem liftEnd_apply (T : Operators S) (f : Raw S) :
    liftEnd S T (realize S f) = realize S (fun n w => T n (f n w)) := rfl

lemma tiny_range {A : ℕ → Type} [∀ n, Finite (A n)] (f : ∀ n, Ω S n → A n)
    (h : Tendsto (fun n => size (S.V n) (A n)) (along S) (𝓝 0)) : Tiny S f :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => size_nonneg _ _) (fun _ => size_le _ (Nat.card_le_card_of_injective _
      (Subtype.val_injective (p := (· ∈ range _)))))

lemma cokernel_size {A : Type} [AddCommGroup A] [Finite A] (T : AddMonoid.End A) :
    size A (A ⧸ T.range) = size A T.ker := by
  have h : size A A = size A (A ⧸ T.range) + size A T.range := by
    rw [← size_prod]
    unfold size
    rw [Nat.card_prod, AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup T.range]
  exact add_left_cancel ((add_comm ..).trans (h.symm.trans (size_map _ T)))

lemma liftEnd_injective (T : Operators S)
    (h : Tendsto (fun n => size (S.V n) (T n).ker) (along S) (𝓝 0)) :
    Injective (liftEnd S T) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨f,rfl⟩ := onto S x
  rw [liftEnd_apply,realizes_zero] at hx
  let pick (n : ℕ) (y : (T n).range) := y.property.choose
  let val (n : ℕ) (w : Ω S n) : (T n).range := ⟨T n (f n w),⟨f n w,rfl⟩⟩
  let g : Raw S := fun n w => pick n (val n w)
  have hg : Tiny S g := hx.observe fun n _ _ he => congrArg (pick n) (Subtype.ext he)
  have hk (n : ℕ) (w : Ω S n) : f n w - g n w ∈ (T n).ker := by
    rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
    exact (val n w).property.choose_spec.symm
  have he : Tiny S (f-g) := (tiny_range S (fun n w => (⟨_,hk n w⟩ : (T n).ker)) h).observe
    (fun _ _ _ h' => congrArg Subtype.val h')
  exact ((realizes_eq S _ _).mpr he).trans ((realizes_zero S _).mpr hg)

lemma liftEnd_surjective (T : Operators S)
    (h : Tendsto (fun n => size (S.V n) (T n).ker) (along S) (𝓝 0)) :
    Surjective (liftEnd S T) := by
  intro x
  obtain ⟨f,rfl⟩ := onto S x
  let q := fun n => QuotientAddGroup.mk' (T n).range
  let pick := fun n => surjInv (QuotientAddGroup.mk'_surjective (T n).range)
  let g : Raw S := fun n w => pick n (q n (f n w))
  have hc : Tiny S (fun n w => q n (f n w)) := by
    apply tiny_range
    simpa only [cokernel_size] using h
  have hg : Tiny S g := hc.observe fun n _ _ he => congrArg (pick n) he
  have hr (n : ℕ) (w : Ω S n) : f n w - g n w ∈ (T n).range :=
    QuotientAddGroup.eq_iff_sub_mem.mp
      (rightInverse_surjInv (QuotientAddGroup.mk'_surjective (T n).range) (q n (f n w))).symm
  let a : Raw S := fun n w => (hr n w).choose
  refine ⟨realize S a, ?_⟩
  rw [liftEnd_apply, show (fun n w => T n (a n w)) = f-g from
    funext fun n => funext fun w => (hr n w).choose_spec, map_sub,
    (realizes_zero S _).mpr hg, sub_zero]

theorem liftEnd_bijective (T : Operators S)
    (h : Tendsto (fun n => size (S.V n) (T n).ker) (along S) (𝓝 0)) :
    Bijective (liftEnd S T) :=
  ⟨liftEnd_injective S T h,liftEnd_surjective S T h⟩

theorem liftEnd_aeval (T : Operators S) (p : ℤ[X]) :
    aeval (liftEnd S T) p = liftEnd S (fun n => aeval (T n) p) := by
  refine (aeval_algHom_apply (RingHom.toIntAlgHom (S := AddMonoid.End (Space S))
    (liftEnd S)) T p).trans ?_
  exact congrArg (liftEnd S) (funext fun n => aeval_pi_apply₂ T p n)

def Regular (T : Operators S) : Prop :=
  ∀ p : ℤ[X], p ≠ 0 →
    Tendsto (fun n => size (S.V n) (aeval (T n) p).ker) (along S) (𝓝 0)

theorem regular_bijective (T : Operators S) (h : Regular S T) (p : ℤ[X]) (hp : p ≠ 0) :
    Bijective (aeval (liftEnd S T) p) := by
  rw [liftEnd_aeval]
  exact liftEnd_bijective S _ (h p hp)

#print axioms liftEnd_bijective
#print axioms liftEnd_aeval
#print axioms regular_bijective

end Graviterra.Hat
