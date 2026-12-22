import TetraStereo.Gaussian.QuantSectionProfile
import TetraStereo.Gaussian.QuantSectionChains
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Graviterra — section cost, finite witnesses and closed sublevels

Work at one integer budget h. O is the space of old labels of arity m+2h,
R the completed relations of arity m and X the positive old central events.
The hypotheses use finite chain extensions only. We construct the infinite
coherent sequence and extract one old label by monotone completeness.
-/

noncomputable section
namespace Graviterra.QuantSection
open Filter Set
open scoped Topology

variable {K V W X R O : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [PartialOrder R] [TopologicalSpace R]
  [Preorder O] [TopologicalSpace O] {h : ℕ}

/-- Finite data. The stage predicate records the chosen embeddings of
the first j+1 blocks. The extension premise is the old comparison step.
All rank conditions are on normalized events, including the full event. -/
structure Model (K V W X R O : Type*) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [PartialOrder R] [TopologicalSpace R]
    [Preorder O] [TopologicalSpace O] (h : ℕ) where
  run : O → R
  scalar : K
  label : O → Submodule K (V × (Fin h → W) × (Fin h → W))
  points : R ↪ Set V
  graph : ∀ L, points (run L) = QuantPolynomial.response (label L) scalar
  continuous : Continuous run
  complete : ∀ l : ℕ → O, Monotone l → ∃ L, Tendsto l atTop (𝓝 L)
  rank : X → R → ℝ
  regular : ∀ x, Continuous (rank x)
  faithful : ∀ P Q, P ≤ Q → (∀ x, rank x P = rank x Q) → P = Q
  lower : ∀ Q : R, IsClosed (Iic Q)
  dim : X → R → ℕ → ℝ
  lead : X → R → ℕ → ℝ
  zero : ∀ x P, dim x P 0 = 0
  step : ∀ x P j, dim x P (j+1) = dim x P j + lead x P j
  grows : ∀ x P, Monotone (lead x P)
  bounded : ∀ x P j, lead x P j ≤ rank x P
  trials : ∀ L x n, ∃ T : QuantPolynomial.Trial K V (Fin h → W) n
    (rank x (run L)) (dim x (run L) n) h, T.label = label L ∧ scalar ∈ T.shifts
  stage : R → ℕ → O → Prop
  start : ∀ P, ∃ L, stage P 0 L
  extend : ∀ P n L, stage P n L → (∀ x, work (lead x P) (n+1) ≤ h) →
    ∃ M, L ≤ M ∧ stage P (n+1) M
  finite : ∀ P n L, stage P n L → ∃ (B : Block K V W h n) (Y : R),
    label L = B.label ∧ points Y = B.values scalar ∧ Y ≤ P ∧
    ∀ x, rank x Y = lead x P n

namespace Model

variable (D : Model K V W X R O h)

def deficit (P : R) (x : X) (n : ℕ) : ℝ := n * D.rank x P - D.dim x P n

/-- Rank-nullity at the leading coefficient gives the finite section sum. -/
theorem dimension (P : R) (x : X) (n : ℕ) :
    D.dim x P n = volume (D.lead x P) n :=
  volume_eq _ _ (D.zero x P) (D.step x P) n

theorem necessary (L : O) (x : X) (n : ℕ) :
    D.deficit (D.run L) x n ≤ h := by
  obtain ⟨T,_,_⟩ := D.trials L x n
  exact T.bound

theorem finite_stage (P : R) (n : ℕ) (L : O) (s : D.stage P n L) :
    D.run L ≤ P ∧ ∀ x, D.rank x (D.run L) = D.lead x P n := by
  obtain ⟨B,Y,e,v,sub,r⟩ := D.finite P n L s
  have eq : D.run L = Y := D.points.injective (by rw [D.graph,e,B.response_eq,v])
  rw [eq]
  exact ⟨sub,r⟩

/-- Build one nested sequence. Choices of old embeddings persist at every step. -/
theorem assemble (P : R) (hw : ∀ x n, work (D.lead x P) n ≤ h) :
    ∃ l : ℕ → O, Monotone l ∧ ∀ n, D.stage P n (l n) := by
  obtain ⟨z,hz⟩ := D.start P
  let S (n : ℕ) := {L // D.stage P n L}
  have nextStep (n : ℕ) (s : S n) : ∃ t : S (n+1), s.val ≤ t.val := by
    obtain ⟨t,le,ht⟩ := D.extend P n s.val s.property (fun x => hw x (n+1))
    exact ⟨⟨t,ht⟩,le⟩
  let u : (n : ℕ) → S n := Nat.rec (motive := S) ⟨z,hz⟩
    (fun n s => (nextStep n s).choose)
  exact ⟨fun n => (u n).val, monotone_nat_of_le_succ
    (fun n => (nextStep n (u n)).choose_spec), fun n => (u n).property⟩

/-- A single old label realizes the limit in the original, fixed arity. -/
theorem sufficient (P : R) (ok : ∀ x n, D.deficit P x n ≤ h) :
    P ∈ Set.range D.run := by
  have data (x : X) := (criterion (h := (h : ℝ)) (D.grows x P) (D.bounded x P)).mp
    (fun n => by rw [← D.dimension]; exact ok x n)
  obtain ⟨l,m,hl⟩ := D.assemble P (fun x => (data x).2)
  obtain ⟨L,lim⟩ := D.complete l m
  have lim' := (D.continuous.tendsto L).comp lim
  refine ⟨L,D.faithful _ _ ?_ ?_⟩
  · exact (D.lower P).mem_of_tendsto lim' (Eventually.of_forall fun n =>
      show D.run (l n) ≤ P from (D.finite_stage _ _ _ (hl n)).1)
  · intro x
    have eq : D.rank x ∘ (D.run ∘ l) = D.lead x P :=
      funext fun n => (D.finite_stage P n _ (hl n)).2 x
    have top := (D.regular x).tendsto (D.run L) |>.comp lim'
    rw [eq] at top
    exact tendsto_nhds_unique top (tendsto_atTop_isLUB (D.grows x P) (data x).1)

/-- The integer sublevel form also covers infinite cost. -/
theorem section_formula (P : R) :
    (∃ L, D.run L = P) ↔ ∀ x (n : ℕ), (n : ℝ) * D.rank x P - D.dim x P n ≤ h := by
  constructor
  · rintro ⟨L,rfl⟩
    exact D.necessary L
  · exact D.sufficient P

/-- Explicit single-label presentation of a completed relation. -/
theorem presentation (P : R) :
    (∃ L : O, ∀ v : V, v ∈ D.points P ↔
      ∃ e : Fin h → W, (v,e,D.scalar • e) ∈ D.label L) ↔
      ∀ x n, D.deficit P x n ≤ h := by
  rw [← show (∃ L, D.run L = P) ↔ ∀ x n, D.deficit P x n ≤ h from D.section_formula P]
  constructor
  · rintro ⟨L,eq⟩
    refine ⟨L,D.points.injective ?_⟩
    rw [D.graph]
    exact Set.ext fun v => (eq v).symm
  · rintro ⟨L,rfl⟩
    exact ⟨L,fun v => by rw [D.graph]; rfl⟩

/-- Equivalent rounded supremum over all finite lengths and positive events. -/
theorem rounded (P : R) :
    P ∈ Set.range D.run ↔ ∀ x n, ⌈D.deficit P x n⌉₊ ≤ h := by
  simp only [Nat.ceil_le]
  exact D.section_formula P

/-- Finite shift tests give continuous upper approximants. No uniform
convergence of the approximants or continuity of the infinite meet is needed. -/
theorem closed_sublevel {I : Type*} (finite : X → ℕ → I → R → ℝ)
    (cont : ∀ x n i, Continuous (finite x n i))
    (desc : ∀ x n P, IsGLB (Set.range fun i => finite x n i P) (D.dim x P n)) :
    IsClosed (Set.range D.run) := by
  have eq : Set.range D.run =
      ⋂ x, ⋂ n : ℕ, ⋂ i, {P | (n : ℝ) * D.rank x P - (h : ℝ) ≤ finite x n i P} := by
    ext P
    simp only [mem_iInter, mem_setOf_eq]
    change (∃ L, D.run L = P) ↔ _
    rw [D.section_formula]
    constructor
    · intro ok x n i
      exact le_trans (by linarith only [ok x n] :
        (n : ℝ) * D.rank x P - h ≤ D.dim x P n) ((desc x n P).1 ⟨i,rfl⟩)
    · intro ok x n
      have b : (n : ℝ) * D.rank x P - h ≤ D.dim x P n := by
        apply (desc x n P).2
        rintro _ ⟨i,rfl⟩
        exact ok x n i
      linarith only [b]
  rw [eq]
  exact isClosed_iInter fun x => isClosed_iInter fun n => isClosed_iInter fun i =>
    isClosed_le ((continuous_const.mul (D.regular x)).sub continuous_const) (cont x n i)

#print axioms dimension
#print axioms necessary
#print axioms finite_stage
#print axioms assemble
#print axioms sufficient
#print axioms section_formula
#print axioms presentation
#print axioms rounded
#print axioms closed_sublevel

end Model
end Graviterra.QuantSection
end
