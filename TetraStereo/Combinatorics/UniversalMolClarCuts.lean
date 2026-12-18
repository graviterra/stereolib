import TetraStereo.Combinatorics.UniversalMolClarSignals

/-! # Detecting all active-edge cuts from the support alone

A signed change of local basis has complemented the right bits.
The physical up-spin count therefore adds the stored left bit
and the complement of the stored right bit. The phase signs
play no role in support.
-/
namespace TetraStereo.Clar
open Finset Equiv MvPolynomial
open scoped Classical
noncomputable section
variable {I : Type*} {E : I → I → Prop} {P : Perm I} {f : Poly (Sites I)}
  {U : Finset (Sites I)} {z : Bits I}

def up (z : Bits I) : Sites I → ℕ :=
  Sum.elim (fun j => (z (.inl j)).toNat) (fun i => (!z (.inr i)).toNat)

def ups (U : Finset (Sites I)) (z : Bits I) := ∑ s ∈ U, up z s
def ConstantCount (U : Finset (Sites I)) (f : Poly (Sites I)) :=
  ∀ z w : Bits I, eval (pt z) f ≠ 0 → eval (pt w) f ≠ 0 → ups U z = ups U w

def contribution (P : Perm I) (U : Finset (Sites I)) (F : Sites I → ℕ) (i : I) :=
  (if Sum.inl (P i) ∈ U then F (.inl (P i)) else 0) +
  (if Sum.inr i ∈ U then F (.inr i) else 0)

variable [Fintype I]

theorem sum_by_pair (P : Perm I) (U : Finset (Sites I)) (F : Sites I → ℕ) :
    ∑ s ∈ U, F s = ∑ i, contribution P U F i := by
  rw [← show (univ.filter fun s => s ∈ U) = U by ext;simp,
    sum_filter,Fintype.sum_sum_type]
  simp only [mem_filter,mem_univ,true_and,contribution,sum_add_distrib]
  rw [← Equiv.sum_comp P (fun i => if Sum.inl i ∈ U then F (.inl i) else 0)]

theorem internal_count (closed : internal P U) (h : fits P z) :
    2 * ups U z = U.card := by
  rw [ups,sum_by_pair P,mul_sum,← sum_const_nat (s := U) (m := 1)
    (f := fun _ => 1) (fun _ _ => rfl) |>.trans (Nat.mul_one _),sum_by_pair P]
  apply sum_congr rfl
  intro i _
  simp only [contribution,up,Sum.elim_inl,Sum.elim_inr,closed i,h i]
  by_cases m : Sum.inr i ∈ U <;> cases z (.inr i) <;> simp [m]

theorem Expansion.constant_iff (c : Chart E) (a : Expansion E f) (U : Finset (Sites I)) :
    ConstantCount U f ↔ ∀ P ∈ a.s, internal P U := by
  constructor
  · intro h P hp v
    obtain ⟨s,t,sw,us,ut⟩ := stripes c (a.ok _ hp) v
    have e := h _ _ (a.isolated hp s us) (a.isolated hp t ut)
    rw [ups,ups,sum_by_pair P,sum_by_pair P,← add_sum_erase _ _ (mem_univ v),
      ← add_sum_erase _ (contribution P U (up (make P t))) (mem_univ v)] at e
    have rest : ∑ i ∈ univ.erase v, contribution P U (up (make P s)) i =
        ∑ i ∈ univ.erase v, contribution P U (up (make P t)) i := by
      apply sum_congr rfl
      intro i hi
      have eq : s (P i) = t (P i) := by_contra fun ne =>
        (mem_erase.mp hi).1 (P.injective ((sw _).mp ne))
      simp [contribution,up,make,eq]
    rw [rest] at e
    have k := Nat.add_right_cancel e
    have n := (sw (P v)).mpr rfl
    simp only [contribution,up,make,Sum.elim_inl,Sum.elim_inr,Function.comp_apply] at k
    by_cases l : Sum.inl (P v) ∈ U <;> by_cases r : Sum.inr v ∈ U <;>
      cases g : s (P v) <;> cases p : t (P v) <;> simp [l,r,g,p] at k n ⊢
  · intro h z w hz hw
    obtain ⟨P,hp,p⟩ := a.compatible _ hz
    obtain ⟨Q,hq,q⟩ := a.compatible _ hw
    have := internal_count (h _ hp) p
    have := internal_count (h _ hq) q
    omega

assert_kernel_only internal_count
assert_kernel_only Expansion.constant_iff
end
end TetraStereo.Clar
