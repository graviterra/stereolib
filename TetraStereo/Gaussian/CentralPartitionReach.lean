import TetraStereo.Gaussian.ScalarReachLimit
import TetraStereo.Gaussian.ColumnInvariantFree

/-!
# Graviterra — an invariant reachable quotient without complements

The increasing reachable sets of an invariant old relation remain
invariant. Their rank limit is invariant too, since the inverse image
under a named endomorphism and intersection are rank contractions.
-/

noncomputable section
namespace Graviterra.CentralPartition
open Function Set Hat ScalarTerms ScalarTable ScalarChain ColumnInvariant Filter
variable {S : Hat.System} {D : Old (Space S)} {I J : Type} [Fintype I] [Fintype J]
  {P : Set (I → Space S)} {Z : Set (J → Space S)}
  {A : ℕ → Set (J → Space S)} (i o : J → I)

omit [Fintype I] [Fintype J] in
theorem reach_fixed (inv : Invariant D P) (n : ℕ) : Invariant D (reach P i o n) := by
  induction n with
  | zero =>
    intro T _ v hv
    rw [show v = 0 from hv]
    exact funext fun _ => T.map_zero
  | succ n ih =>
    rintro T t _ ⟨v,hv,rfl⟩
    exact ⟨T ∘ v,⟨inv T t _ hv.1,ih T t _ hv.2⟩,rfl⟩

variable (hd : InAmbient (ambient S) D)
include hd

omit [Fintype I] in
theorem limit_fixed (ha : ∀ n, D.has (A n)) (hz : D.has Z)
    (inv : ∀ n, Invariant D (A n)) (conv : Converges S A Z) :
    Invariant D Z := by
  intro T t v hv
  let L := act T J
  have b : (ambient S).alg.has (plot L) := act_has (hd t)
  have u := hd hz
  have w := pre_has b u
  have c : Converges S A (Z ∩ L ⁻¹' Z) := by
    intro ε pos
    filter_upwards [conv _ (half_pos pos)] with n hn
    have a := hd (ha n)
    have y := pre_has b a
    have eq : A n ∩ L ⁻¹' A n = A n :=
      inter_eq_self_of_subset_left (inv n T t)
    have h₁ : gap (Z ∩ L ⁻¹' Z) (A n ∩ L ⁻¹' Z) ≤ gap Z (A n) :=
      inter_dist (ranks S) u a w
    have h₂ : gap (A n ∩ L ⁻¹' Z) (A n ∩ L ⁻¹' A n) ≤ gap Z (A n) := by
      rw [inter_comm (A n),inter_comm (A n)]
      exact (inter_dist (ranks S) w y a).trans (pre_dist (ranks S) b u a)
    rw [eq] at h₂
    have h₃ := gap_triangle ((ambient S).alg.cap u w) ((ambient S).alg.cap a w) a
    change gap Z (A n) < ε / 2 at hn
    exact h₃.trans_lt ((add_le_add h₁ h₂).trans_lt (by linarith only [hn]))
  have e := identified u ((ambient S).alg.cap u w) (fun n => hd (ha n)) conv c
  exact (e.subset hv).2

theorem reachable (cl : ScalarGenerated.Closed (ambient S) D)
    (hp : D.has P) (inv : Invariant D P) :
    ∃ Z : Set (J → Space S), D.has Z ∧ Invariant D Z ∧
      (∀ v ∈ P, select i v ∈ Z → select o v ∈ Z) ∧
      ∀ X : Space S →+ Space S, (ambient S).alg.has (ScalarTerms.graph X) →
        Preserves D X → ScalarTable.residual i o X '' restrictInput P i Z = Z := by
  have h := reach_has i o hp
  obtain ⟨Z,hz,conv⟩ := ascending hd cl h (reach_mono i o ((ambient S).zero (hd hp)))
  have r := limit_range i o hd hp (select_has (ambient S).alg o) hz conv (reach_succ _ _ _)
  refine ⟨_,hz,limit_fixed hd h hz (reach_fixed i o inv) conv,
    fun v hv a => r.subset ⟨v,⟨hv,a⟩,rfl⟩,?_⟩
  intro X hx keep
  exact limit_range i o hd hp (graph_residual i o hx) hz conv (step_image i o hd hp keep)

end Graviterra.CentralPartition

#print axioms Graviterra.CentralPartition.reach_fixed
#print axioms Graviterra.CentralPartition.limit_fixed
#print axioms Graviterra.CentralPartition.reachable
