import TetraStereo.Replication.GraphMargin

/-!
# Three attained extrema for the same pair restrictions

The target t in the integer problem is specified before the experiment.
A strict positive total and a total of at least one are distinct conditions.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
open scoped Classical
universe u
variable {I : Type u} [Fintype I] [Nonempty I]

/-- All guaranteed margins on finite legal tables. -/
def margins (G : Graph I) : Set ℝ :=
  {δ | ∃ (J : Type u) (_inst : Fintype J) (g : I → J → ℝ), Legal G g ∧
    ∃ p ∈ stdSimplex ℝ J, ∀ i, δ ≤ ∑ j, g i j * p j}

/-- Word lengths attaining an absolute target on every row. -/
def targetLengths (G : Graph I) (t : ℕ) : Set ℕ :=
  {n | ∃ (J : Type u) (_inst : Fintype J) (g : I → J → ℝ) (w : J → ℕ),
    Legal G g ∧ (∀ i, (t : ℝ) ≤ ∑ j, g i j * (w j : ℝ)) ∧ ∑ j, w j = n}

/-- Word lengths for strict wins under rowwise uniform positive gains. -/
def uniformLengths (G : Graph I) : Set ℕ :=
  {n | ∃ (J : Type u) (_inst : Fintype J) (g : I → J → ℝ) (w : J → ℕ),
    Legal G g ∧ Uniform g ∧ (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) ∧ ∑ j, w j = n}

private theorem target_lower {G : Graph I} {f : I → ℕ} (opt : Optimal.{u,u} G f)
    {J : Type u} [Fintype J] (g : I → J → ℝ) (hg : Legal G g)
    (w : J → ℕ) (t : ℕ) (hw : ∀ i, (t : ℝ) ≤ ∑ j, g i j * (w j : ℝ)) :
    t * (∑ i, paths G f i) ≤ ∑ j, w j := by
  by_cases zero : (∑ j, w j) = 0
  · have z := (sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le (w j))).mp zero
    obtain ⟨i⟩ := ‹Nonempty I›
    have ht : (t : ℝ) ≤ 0 := by simpa [fun j => z j (mem_univ j)] using hw i
    have he : t = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast ht)
    simp [he]
  let N : ℝ := ∑ j, (w j : ℝ)
  have pos : 0 < N := by unfold N; exact_mod_cast Nat.pos_of_ne_zero zero
  let p := fun j => (w j : ℝ) / N
  have div_sum (a : J → ℝ) : (∑ j, a j / N) = (∑ j, a j) / N := by
    simp only [div_eq_mul_inv, sum_mul]
  have hp : p ∈ stdSimplex ℝ J := by
    refine ⟨fun j => div_nonneg (Nat.cast_nonneg _) pos.le, ?_⟩
    simp only [p, div_sum]
    exact div_self pos.ne'
  have h := opt.upper g hg p hp (t / N) (fun i => by
    simp only [p, ← mul_div_assoc, div_sum]
    exact div_le_div_of_nonneg_right (hw i) pos.le)
  have le := (div_le_div_iff₀ pos opt.positive).mp h
  rw [one_mul] at le
  unfold weight N at le
  exact_mod_cast le

/-- The same order gives the continuous optimum, the strict uniform
minimum and the absolute target minimum for every natural number t. -/
theorem graph_extrema (G : Graph I) :
    ∃ f : I → ℕ, Optimal.{u,u} G f ∧
      IsGreatest (margins G) (1 / weight G f) ∧
      IsLeast (uniformLengths G) (∑ i, paths G f i) ∧
      ∀ t : ℕ, IsLeast (targetLengths G t) (t * ∑ i, paths G f i) := by
  obtain ⟨f,opt⟩ := graph_margin.{u,u} G
  refine ⟨f,opt,⟨⟨I,inferInstance,_,opt.legal,_,opt.simplex,
    fun i => (opt.attains i).symm.le⟩,?_⟩,⟨⟨I,inferInstance,_,paths G f,opt.legal,
    uniform_gains G f,fun i => by rw [opt.word]; exact one_pos,rfl⟩,?_⟩,?_⟩
  · rintro δ ⟨J,inst,g,hg,p,hp,h⟩
    exact opt.upper g hg p hp δ h
  · rintro _ ⟨J,inst,g,w,hg,hu,hw,rfl⟩
    exact delay_bound opt.cheapest g hg hu w hw
  intro t
  refine ⟨⟨I,inferInstance,_,fun j => t * paths G f j,opt.legal,?_,(mul_sum univ _ t).symm⟩,?_⟩
  · intro i
    simp only [Nat.cast_mul,mul_left_comm _ (t : ℝ),← mul_sum,opt.word,mul_one,le_refl]
  · rintro _ ⟨J,inst,g,w,hg,hw,rfl⟩
    exact target_lower opt g hg w t hw

#print axioms graph_extrema
end Replication.GraphMargin
