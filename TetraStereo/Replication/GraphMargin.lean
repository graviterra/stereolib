import TetraStereo.Replication.GraphNormal
import TetraStereo.Replication.GraphOptimum
import TetraStereo.Replication.GraphMixture
import TetraStereo.Replication.GraphUniform

/-!
# Exact continuous margin for arbitrary finite pair restrictions

The reciprocal of the best margin is the smallest total weight of
increasing paths. For each legal experiment one rival distribution
bounds all its probes by the same margin.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset

universe u v
variable {I : Type u} [Fintype I] [Nonempty I]

/-- The graph itself is the only input. The winning word on the
attaining table is componentwise least on that table. -/
theorem graph_margin (G : Graph I) : ∃ f, Optimal.{u,v} G f :=
  optimum G (normal G)

/-- The same order works against every finite experiment. The
blocking distribution may depend on the experiment. -/
theorem graph_mixture (G : Graph I) :
    ∃ f, Optimal.{u,v} G f ∧
      ∀ {J : Type v} [Fintype J] (g : I → J → ℝ), Legal G g →
        ∃ w ∈ stdSimplex ℝ I, ∀ j, (∑ i, w i * g i j) ≤ 1 / weight G f := by
  obtain ⟨f,h⟩ := graph_margin.{u,v} G
  exact ⟨f,h,fun g hg => mixture g _ (h.upper g hg)⟩


/-- The positive scores in a row are constant. Different rows can
have different scales. Losses can still vary arbitrarily. -/
def Uniform {J : Type v} (g : I → J → ℝ) : Prop :=
  ∀ i, ∃ c : ℝ, 0 < c ∧ ∀ j, 0 < g i j → g i j = c

omit [Fintype I] [Nonempty I] in
theorem uniform_gains (G : Graph I) (f : I → ℕ) [DecidableEq I] :
    Uniform (gains (ordered G f)) := by
  intro i
  refine ⟨1,one_pos,fun j h => ?_⟩
  by_cases e : i = j
  · subst j
    simp [gains,ordered]
  simp only [gains,if_neg e,ordered] at h
  split at h <;> linarith [Nat.cast_nonneg (α := ℝ) (G.q i j)]

omit [Nonempty I] in
theorem delay_bound {G : Graph I} {f : I → ℕ} (hf : Cheapest G f)
    {J : Type v} [Fintype J] (g : I → J → ℝ) (hg : Legal G g) (hu : Uniform g)
    (w : J → ℕ) (hw : ∀ i, 0 < ∑ j, g i j * (w j:ℝ)) :
    (∑ i, paths G f i) ≤ ∑ j, w j := by
  choose c hc he using hu
  let a := fun i j => g i j / c i
  have pos (i j) : 0 < a i j ↔ 0 < g i j := div_pos_iff_of_pos_right (hc i)
  have one (i j) (p : 0 < a i j) : a i j = 1 := by
    unfold a
    rw [he i j ((pos i j).mp p), div_self (hc i).ne']
  have eq (i) (b : J → ℕ) :
      ∑ j, a i j * (b j:ℝ) = (∑ j, g i j * (b j:ℝ)) / c i := by
    simp only [a,div_mul_eq_mul_div]
    simp only [div_eq_mul_inv,sum_mul]
  have legal : Legal G a := by
    refine ⟨fun i j => ?_,fun i k j p r => hg.single _ _ _ ((pos i j).mp p)
      ((pos k j).mp r),?_⟩
    · rcases le_or_gt (a i j) 0 with h|h
      · exact h.trans zero_le_one
      · exact (one i j h).le
    intro i k e b hb
    rw [eq,eq]
    exact (hg.block i k e b hb).imp
      (fun h => div_nonpos_of_nonpos_of_nonneg h (hc i).le)
      (fun h => div_nonpos_of_nonpos_of_nonneg h (hc k).le)
  obtain ⟨L,n,hL,hn,le⟩ := uniform_reduce G a legal one w
    (fun i => by rw [eq]; exact div_pos (hw i) (hc i))
  obtain ⟨d,hd,hm,hp,hs⟩ := seed n hL hn
  obtain ⟨t,ht,bt⟩ := supplied_normal G L (fun i => (n i:ℝ)) d
    ⟨hL,hd,hm,hp⟩ (fun i => Nat.cast_nonneg _) hs
  have b : (∑ i, paths G t i) ≤ ∑ i, n i := by exact_mod_cast bt
  exact (hf.2 _ ht).trans (b.trans le)

open scoped Classical in
/-- One experiment attains the best possible margin over all legal
experiments and the earliest joint win over row-uniform experiments. -/
theorem graph_delay (G : Graph I) :
    ∃ f, Optimal.{u,v} G f ∧ Uniform (gains (ordered G f)) ∧
      ∀ {J : Type v} [Fintype J] (g : I → J → ℝ), Legal G g → Uniform g →
        ∀ w : J → ℕ, (∀ i, 0 < ∑ j, g i j * (w j:ℝ)) →
          (∑ i, paths G f i) ≤ ∑ j, w j := by
  obtain ⟨f,h⟩ := graph_margin.{u,v} G
  exact ⟨f,h,uniform_gains G f,fun g hg hu => delay_bound h.cheapest g hg hu⟩

#print axioms graph_margin
#print axioms graph_mixture
#print axioms uniform_gains
#print axioms delay_bound
#print axioms graph_delay
end Replication.GraphMargin
