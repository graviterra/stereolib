import TetraStereo.Gaussian.CentralPartitionLeading
import TetraStereo.Gaussian.ScalarColumnExact

/-!
# Graviterra — exact unary central-polynomial criterion for avoidance

In a closed old diagram with invariant unary summands, an arithmetic preserving
operator avoids every old quotient prediction if and only if a monic
central polynomial in it never kills a nonzero vector. One may even use
arbitrary old coefficients. The equivalent nonmonic criterion detects
every coefficient separately on the tested vector. Failure at length
n+1 already produces a central monic obstruction of degree at most n.
-/

noncomputable section
namespace Graviterra.CentralPartition
open Function Set Hat ScalarTerms ScalarTable ScalarIteration
variable {V : Type} [AddCommGroup V] {D : Old V} {T : V →+ V}

theorem Central.neg [Module ℚ V] (t : Central D T) (lin : WithLinear D ℚ) :
    Central D (-T) := by
  let N : V →+ V := -(AddMonoidHom.id V)
  have e : D.has (ScalarTerms.graph N) := by
    have n := lin.scalar (-1 : ℚ)
    simp only [neg_one_smul] at n
    exact n
  refine ⟨?_,?_⟩
  · rw [← show N.comp T = -T from AddMonoidHom.ext (fun _ => rfl)]
    exact old_comp e t.old
  intro U u x
  change -(T (U x)) = U (-(T x))
  rw [U.map_neg,t.comm U u]

section
variable {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
  {X : AddMonoid.End (Space S)} {n : ℕ}
  (lin : WithLinear D ℚ)
include lin

theorem IndependentPowers.isolated (h : IndependentPowers D X n) :
    Isolated D (column X n) := by
  classical
  intro i s hi T t M m x eq
  let j : Option s → Index n Unit := fun a => Option.elim a i Subtype.val
  have inj : Injective j := by
    rintro (_|a) (_|b) he
    · rfl
    · exact (hi ((show i = b.val from he).symm ▸ b.property)).elim
    · exact (hi ((show a.val = i from he) ▸ a.property)).elim
    exact congrArg some (Subtype.ext he)
  let k := fun a => (j a).1.val
  have u : Injective k := fun _ _ e => inj (Prod.ext (Fin.ext e) (Subsingleton.elim _ _))
  let C : Option s → Space S →+ Space S := fun a => Option.elim a T (fun b => -M b)
  have cen (a : Option s) : Central D (C a) := by
    cases a with
    | none => exact t
    | some b => exact (m b).neg lin
  have zero : ∑ a : Option s, C a ((X^(k a)) x) = 0 := by
    rw [Fintype.sum_option]
    change T (column X n i x) + ∑ b : s, -(M b (column X n b.val x)) = 0
    rw [Finset.sum_neg_distrib,eq,add_neg_cancel]
  exact h Finset.univ k u.injOn (fun a _ => Nat.le_of_lt_succ (j a).1.isLt)
    C (fun a _ => cen a) x zero none (Finset.mem_univ _)

variable (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (split : Events D) (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X)
include hd cl split hx keep

theorem NoCentral.density (h : NoCentral D X n) : Density D X n :=
  (IndependentPowers.isolated lin (h.independent hd split keep)).density hd cl lin split hx keep

theorem short_obstruction (bad : ¬ Density D X n) :
    ∃ d ≤ n, ∃ (I : Type) (s : Finset I) (k : I → ℕ), (∀ i ∈ s, k i < d) ∧
      ∃ A : I → Space S →+ Space S, (∀ i ∈ s, Central D (A i)) ∧
      ∃ x, (X^d) x + ∑ i ∈ s, A i ((X^(k i)) x) = 0 ∧ x ≠ 0 := by
  have h : ¬ NoCentral D X n := fun a => bad (a.density lin hd cl split hx keep)
  unfold NoCentral at h
  push Not at h
  exact h

theorem central_test : Avoids D X ↔ ∀ n, NoCentral D X n :=
  ⟨fun a n => (no_recurrence hd cl lin a n).central,
    fun h => (all_iff hd cl lin hx keep).mp fun n => (h n).density lin hd cl split hx keep⟩

theorem old_test : Avoids D X ↔ ∀ n, NoRecurrence D X n :=
  ⟨no_recurrence hd cl lin,fun h =>
    (central_test lin hd cl split hx keep).mpr fun n => (h n).central⟩

theorem polynomial_test : Avoids D X ↔ ∀ n, IndependentPowers D X n :=
  ⟨fun a n => ((no_recurrence hd cl lin a n).central).independent hd split keep,
    fun h => (all_iff hd cl lin hx keep).mp fun n =>
      (IndependentPowers.isolated lin (h n)).density hd cl lin split hx keep⟩

end
end Graviterra.CentralPartition

#print axioms Graviterra.CentralPartition.short_obstruction
#print axioms Graviterra.CentralPartition.central_test
#print axioms Graviterra.CentralPartition.old_test
#print axioms Graviterra.CentralPartition.polynomial_test
