import TetraStereo.Combinatorics.UniversalMolClarFourWitness

/-! # An exterior state and the enlarged cone for unrestricted competitors -/
namespace TetraStereo.Clar.Outer
open Finset Quantum Matching Support Four Inertia
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop}

def All (M : Obs (Bits I)) :=
  ∃ (r : ℕ) (A : Ens (Bits I) r), energy A = 1 ∧ gram A = M

theorem admissible {M : Obs (Bits I)} (p : Data E M) : All M := by
  obtain ⟨r,A,_,m,h⟩ := p
  exact ⟨r,A,m,h⟩

def blank (I : Type*) : Bits I := fun _ => false
def outside (I : Type*) := vector (delta (blank I))
abbrev Labels (E : I → I → Prop) := Option (Pair E)

def widen (E : I → I → Prop) : (Labels E → ℝ) →ₗ[ℝ] Obs (Bits I) where
  toFun a := cone E (a ∘ some) + (a none) • gram (outside I)
  map_add' a b := by
    rw [show (a+b) ∘ some = a ∘ some + b ∘ some from rfl,map_add,Pi.add_apply,add_smul]
    abel
  map_smul' t a := by
    rw [show (t • a) ∘ some = t • (a ∘ some) from rfl,map_smul,Pi.smul_apply,smul_add,smul_assoc]
    rfl

theorem at_blank [Nonempty I] (w : Pair E → ℝ) : cone E w (blank I) (blank I) = 0 := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have a (P : Drawing E) : Product.code E P (blank I) = 0 := by
    have n : ¬fits P.val (Bonds.flipped (blank I)) := fun h => Bool.false_ne_true (h i)
    rw [Product.code,Bonds.encoded,if_neg n,mul_zero]
  change push (Product.code E) _ _ _ = 0
  simp [push,a]

theorem widen_inj [Nonempty I] (c : Chart E) : Function.Injective (widen E) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a h
  change cone E (a ∘ some) + a none • gram (outside I) = 0 at h
  have v := congrFun (congrFun h (blank I)) (blank I)
  have z : a none = 0 := by
    simpa [at_blank,outside,delta,gram,vector,←Complex.coe_smul] using v
  rw [z,zero_smul,add_zero] at h
  have e : a ∘ some = 0 := cone_inj c (h.trans (map_zero _).symm)
  funext j
  cases j
  · exact z
  exact congrFun e _

def append (z : ℝ) {r : ℕ} (A : Ens (Bits I) r) : Ens (Bits I) (r+1) :=
  fun x => Fin.cons ((Real.sqrt z : ℂ) * delta (blank I) x) (A x)

omit [Fintype I] in
theorem gram_append {z : ℝ} (p : 0 ≤ z) {r : ℕ} (A : Ens (Bits I) r) :
    gram (append z A) = gram A + z • gram (outside I) := by
  funext i j
  rw [gram,Fin.sum_univ_succ]
  simp only [append,Fin.cons_zero,Fin.cons_succ,map_mul,Complex.conj_ofReal,Pi.add_apply,
    Pi.smul_apply,←Complex.coe_smul,smul_eq_mul,outside,vector,gram,Fintype.sum_unique]
  rw [mul_mul_mul_comm,←Complex.ofReal_mul,Real.mul_self_sqrt p,add_comm]

theorem all (a : Labels E → ℝ) (p : ∀ j, 0 ≤ a j) (h : mass (widen E a) = 1) :
    All (widen E a) := by
  let A := encode (Product.code E) (Four.mix (a ∘ some))
  have t : gram (append (a none) A) = widen E a := by
    rw [gram_append (p none),show gram A = cone E (a ∘ some) from cone_gram _ (fun j => p (some j))]
    rfl
  exact ⟨_,_,by rw [←mass_gram,t,h],t⟩

assert_kernel_only widen_inj
assert_kernel_only all
end
end TetraStereo.Clar.Outer
