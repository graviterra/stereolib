import TetraStereo.Gaussian.HatRankMetric
import TetraStereo.Gaussian.HatTable
import TetraStereo.Gaussian.ScalarGenerated

/-!
# Graviterra — monotone convergence inside an old diagram

An increasing sequence of old predicates of fixed finite arity is
Cauchy for the arithmetic rank metric. Its actual limit is an old
predicate whenever the selected diagram is closed in that metric.
-/

noncomputable section
namespace Graviterra.ScalarChain

open Set Function Filter ScalarTable ScalarTerms Hat
open scoped Topology
attribute [local instance] Hat.rankMetric

variable {S : Hat.System} {I : Type} [Fintype I] {D : Old (Space S)}
  {P : ℕ → Set (I → Space S)}

def Converges (S : Hat.System) (P : ℕ → Set (I → Space S)) (X : Set (I → Space S)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, gap X (P n) < ε

theorem ascending (inc : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
    (h : ∀ j, D.has (P j)) (mono : Monotone P) :
    ∃ X, D.has X ∧ Converges S P X := by
  let X : ℕ → Object S I := fun n => ⟨P n,inc (h n)⟩
  let r : ℕ → ℝ := fun n => rank (P n)
  have bdd : BddAbove (range r) := by
    refine ⟨(Fintype.card I : ℝ),?_⟩
    rintro _ ⟨i,rfl⟩
    exact bound (ranks S) (inc (h i))
  have cauchy : CauchySeq X := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := exists_lt_of_lt_ciSup (show (⨆ i, r i) - ε < ⨆ i, r i from
      sub_lt_self _ hε)
    refine ⟨N,fun n hn => ?_⟩
    change rank (P n) + rank (P N) - 2 * rank (P n ∩ P N) < ε
    rw [inter_eq_self_of_subset_right (mono hn)]
    change r n + r N - 2 * r N < ε
    linarith only [le_ciSup bdd n,hN]
  letI := rank_complete S I
  obtain ⟨Y,hy⟩ := cauchySeq_tendsto_of_complete cauchy
  have hl : Converges S P Y.val := by
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp hy) ε hε] with n hn
    rw [dist_comm] at hn
    exact hn
  refine ⟨_,cl Y.property ?_,hl⟩
  intro ε hε
  obtain ⟨n,hn⟩ := (hl ε hε).exists
  exact ⟨P n,h n,hn⟩

theorem identified {X Y : Set (I → Space S)} (hx : Named X) (hy : Named Y)
    (hp : ∀ i, Named (P i)) (p : Converges S P X) (q : Converges S P Y) : X = Y := by
  apply dist_zero (ranks S) hx hy
  by_contra! pos
  obtain ⟨n,hx',hy'⟩ := ((p _ (half_pos pos)).and (q _ (half_pos pos))).exists
  have t := gap_triangle hx (hp n) hy
  have s : gap (P n) Y = gap Y (P n) := dist_symm (ranked S) _ _
  rw [s] at t
  change gap X (P n) < gap X Y / 2 at hx'
  change gap Y (P n) < gap X Y / 2 at hy'
  linarith only [t,hx',hy']

omit [Fintype I] in
theorem Converges.succ {X : Set (I → Space S)} (p : Converges S P X) :
    Converges S (fun n => P (n+1)) X :=
  fun ε hε => (tendsto_add_atTop_nat 1).eventually (p ε hε)

#print axioms ascending
#print axioms identified
#print axioms Converges.succ

end Graviterra.ScalarChain
end
