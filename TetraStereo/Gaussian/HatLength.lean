import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Tactic.Linarith

/-!
# Graviterra — finite image entropy and the arithmetic function quotient

At depth n the input alphabet is a finite abelian group. We charge a function
the logarithm of the size of its attained image, divided by the logarithm
of the alphabet size. Quotient only by functions with negligible image.
-/

noncomputable section
namespace Graviterra.Hat

open Set Function Filter
open scoped Topology

/-- General finite alphabets, with the number of readout positions going to infinity. -/
structure System where
  V : ℕ → Type
  [group : ∀ n, AddCommGroup (V n)]
  [fin : ∀ n, Fintype (V n)]
  [nt : ∀ n, Nontrivial (V n)]
  U : Ultrafilter ℕ
  cofinal : (U : Filter ℕ) ≤ atTop

attribute [instance] System.group System.fin System.nt

variable {E A B C I : Type}

/-- Length in units of a single copy of the base alphabet. -/
def size (E A : Type) : ℝ := Real.log (Nat.card A) / Real.log (Nat.card E)

lemma size_congr (E : Type) (e : A ≃ B) : size E A = size E B := by
  unfold size
  rw [Nat.card_congr e]

variable [Finite E] [Nontrivial E]

lemma log_pos (E : Type) [Finite E] [Nontrivial E] : 0 < Real.log (Nat.card E) := by
  apply Real.log_pos
  exact_mod_cast Finite.one_lt_card (α := E)

lemma size_nonneg (E A : Type) [Finite E] [Nontrivial E] [Finite A] [Nonempty A] :
    0 ≤ size E A := by
  apply div_nonneg _ (log_pos E).le
  apply Real.log_nonneg
  exact_mod_cast Nat.card_pos (α := A)

lemma size_le (E : Type) [Finite E] [Nontrivial E] [Finite A] [Nonempty A]
    (h : Nat.card A ≤ Nat.card B) : size E A ≤ size E B := by
  apply div_le_div_of_nonneg_right _ (log_pos E).le
  apply Real.log_le_log
  · exact_mod_cast Nat.card_pos (α := A)
  exact_mod_cast h

lemma size_prod (E A B : Type) [Finite A] [Finite B] [Nonempty A] [Nonempty B] :
    size E (A × B) = size E A + size E B := by
  unfold size
  rw [Nat.card_prod, Nat.cast_mul, Real.log_mul, add_div]
  · exact_mod_cast (Nat.card_pos (α := A)).ne'
  · exact_mod_cast (Nat.card_pos (α := B)).ne'

lemma size_pi (E : Type) [Fintype I] (B : I → Type) [∀ i, Finite (B i)]
    [∀ i, Nonempty (B i)] : size E (∀ i, B i) = ∑ i, size E (B i) := by
  unfold size
  rw [Nat.card_pi, Nat.cast_prod, Real.log_prod]
  · simp only [div_eq_mul_inv, Finset.sum_mul]
  intro i _
  exact_mod_cast (Nat.card_pos (α := B i)).ne'

lemma size_self (E : Type) [Finite E] [Nontrivial E] : size E E = 1 :=
  div_self (log_pos E).ne'

lemma size_power (E I : Type) [Finite E] [Nontrivial E] [Fintype I] :
    size E (I → E) = Fintype.card I := by
  rw [size_pi E (fun _ : I => E)]
  simp [size_self]

lemma size_sub (E : Type) [Finite E] [Nontrivial E] [Finite A] [AddCommGroup A]
    (P : AddSubgroup A) : size E P ≤ size E A :=
  size_le E (Nat.card_le_card_of_injective _ (Subtype.val_injective (p := (· ∈ P))))

lemma size_map (E : Type) [AddCommGroup A] [AddCommGroup B] [Finite A]
    (f : A →+ B) : size E A = size E f.range + size E f.ker := by
  rw [← size_congr E (QuotientAddGroup.quotientKerEquivRange f).toEquiv,
    ← size_prod]
  unfold size
  rw [Nat.card_prod, AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker]

/-- An observable cannot distinguish more inputs than one determining it. -/
lemma size_observe (E : Type) [Finite E] [Nontrivial E] [Finite A] [Nonempty A]
    [Finite C] (f : A → B) (g : A → C)
    (h : ∀ x y, g x = g y → f x = f y) :
    size E (range f) ≤ size E (range g) := by
  let φ : range f → range g := fun b => ⟨g b.property.choose, mem_range_self _⟩
  have hin : Injective φ := by
    intro x y he
    apply Subtype.ext
    exact x.property.choose_spec.symm.trans ((h _ _ (congrArg Subtype.val he)).trans
      y.property.choose_spec)
  exact size_le E (Nat.card_le_card_of_injective _ hin)

lemma size_pair (E : Type) [Finite E] [Nontrivial E] [Finite A] [Nonempty A]
    {D : Type} (f : A → B) (g : A → C) (t : A → D)
    (h : ∀ x y, g x = g y → t x = t y → f x = f y) :
    size E (range f) ≤ size E (range g) + size E (range t) := by
  let φ : range f → range g × range t :=
    fun b => (⟨g b.property.choose, mem_range_self _⟩,
              ⟨t b.property.choose, mem_range_self _⟩)
  have hin : Injective φ := by
    intro x y he
    apply Subtype.ext
    exact x.property.choose_spec.symm.trans ((h _ _
      (congrArg (fun z => z.1.val) he) (congrArg (fun z => z.2.val) he)).trans
      y.property.choose_spec)
  rw [← size_prod]
  exact size_le E (Nat.card_le_card_of_injective _ hin)

variable (S : System)

/-- Stage index n corresponds to positive depth N = n + 1. -/
abbrev Ω (n : ℕ) := Fin (n + 1) → S.V n
abbrev Raw := (n : ℕ) → Ω S n → S.V n
abbrev along : Filter ℕ := S.U

lemma bounded_limit {f : ℕ → ℝ} {b : ℝ} (hf : ∀ n, 0 ≤ f n) (hb : ∀ n, f n ≤ b) :
    Tendsto f (along S) (𝓝 (limUnder (along S) f)) := by
  obtain ⟨x,_,hx⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := b)).ultrafilter_le_nhds'
    (S.U.map f) (show ∀ᶠ n in along S, f n ∈ Icc 0 b from
      Eventually.of_forall (fun n => ⟨hf n,hb n⟩))
  exact tendsto_nhds_limUnder ⟨x,hx⟩

def cost {A : ℕ → Type} (f : (n : ℕ) → Ω S n → A n) (n : ℕ) :=
  size (S.V n) (range (f n))

def Tiny {A : ℕ → Type} (f : (n : ℕ) → Ω S n → A n) : Prop :=
  Tendsto (cost S f) (along S) (𝓝 0)

variable {S} {X Y Z : ℕ → Type}
variable {f : (n : ℕ) → Ω S n → X n} {g : (n : ℕ) → Ω S n → Y n}
variable {t : (n : ℕ) → Ω S n → Z n}

lemma Tiny.observe [∀ n, Finite (X n)] (hf : Tiny S f)
    (h : ∀ n x y, f n x = f n y → g n x = g n y) : Tiny S g :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hf
    (fun _ => size_nonneg _ _) (fun n => size_observe _ _ _ (h n))

lemma Tiny.pair (hf : Tiny S f) (hg : Tiny S g)
    (h : ∀ n x y, f n x = f n y → g n x = g n y → t n x = t n y) : Tiny S t := by
  have upper := Tendsto.add hf hg
  rw [zero_add] at upper
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper
    (fun _ => size_nonneg _ _) (fun n => size_pair _ _ _ _ (h n))

lemma tiny_const (S : System) (x : (n : ℕ) → X n) :
    Tiny S (fun n _ => x n) := by
  have h : cost S (fun n _ => x n) = fun _ => 0 := by
    funext n
    simp [cost, size, Set.range_const]
  rw [Tiny,h]
  exact tendsto_const_nhds

def noise (S : System) : AddSubgroup (Raw S) where
  carrier := {f | Tiny S f}
  zero_mem' := tiny_const S (fun _ => 0)
  add_mem' := by
    intro f g hf hg
    exact Tiny.pair hf hg (fun n x y h k => congrArg₂ (· + ·) h k)
  neg_mem' := by
    intro f hf
    exact Tiny.observe hf fun n x y h => congrArg Neg.neg h

abbrev Space (S : System) := Raw S ⧸ noise S
abbrev realize (S : System) := QuotientAddGroup.mk' (noise S)

lemma realizes_zero (S : System) (f : Raw S) : realize S f = 0 ↔ Tiny S f :=
  QuotientAddGroup.eq_zero_iff _

lemma realizes_eq (S : System) (f g : Raw S) :
    realize S f = realize S g ↔ Tiny S (f-g) := by
  rw [← realizes_zero, map_sub, sub_eq_zero]

lemma onto (S : System) : Surjective (realize S) :=
  QuotientAddGroup.mk'_surjective _

#print axioms size_pair
#print axioms size_map
#print axioms bounded_limit
#print axioms realizes_eq
#print axioms onto

end Graviterra.Hat
