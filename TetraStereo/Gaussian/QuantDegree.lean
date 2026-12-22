import TetraStereo.Gaussian.QuantEstimate

/-!
# Graviterra — sharp degree theorem in a ranked scalar model

The admissible labels have fixed arity 2+2h. The only upper-bound input is
old comparison with prescribed summands and oldness of their linear images.
The lower-bound input is the common-value specialization data of DEGREE §2.
The minima concern actual binary relations and total linear operators.
-/

noncomputable section
namespace Graviterra.Quant
open ScalarPacking Function

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] {d h : ℕ}
  (D : Geometry K W) (old : Label K W h → Prop) (x : K) (p q : Fin (d+1) → K)

def slope := value p x / value q x

/-- The split E,F is used for a relation and E,H for a total map.
The linear images are defined without access to x. -/
def Comparison : Prop :=
  ∀ w z : ℝ, 0 ≤ w → 0 ≤ z → w + z ≤ 1 → w * d ≤ h →
    ∃ (E F H : Submodule K W) (enc : (Fin d → E) →ₗ[K] (Fin h → W)),
      D.U.good E ∧ D.U.good F ∧ D.U.dim E = w ∧ D.U.dim F = z ∧
      Disjoint E F ∧ IsCompl E H ∧ Injective enc ∧
      old (packedLabel E F F enc p q) ∧ old (packedLabel E H ⊥ enc p q)

structure Problem : Prop where
  positive : 0 < d
  numerator : value p x ≠ 0
  denominator : value q x ≠ 0
  compare : Comparison D old p q
  study : ∀ L, old L → Nonempty (Trials D L d x (slope x p q))

def distances (a : K) : Set ℝ :=
  {r | ∃ L, old L ∧ distance D a (response L x) = r}

def fixedDistances (a : K) (b : ℝ) : Set ℝ :=
  {r | ∃ L, old L ∧ D.dim (response L x) = b ∧ distance D a (response L x) = r}

def errors (a : K) : Set ℝ :=
  {r | ∃ L, old L ∧ ∃ T : Module.End K W, response L x = T.graph ∧ error D a T = r}

variable {D old x p q} (P : Problem D old x p q)
include P

theorem Problem.packing {w z : ℝ} (hw : 0 ≤ w) (hz : 0 ≤ z) (hs : w + z ≤ 1)
    (hb : w ≤ (h : ℝ) / d) :
    (1-w ∈ fixedDistances D old x (slope x p q) (w + 2*z)) ∧
    (1-w ∈ errors D old x (slope x p q)) := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr P.positive
  obtain ⟨E,F,H,enc,ge,gf,de,df,hdis,c,hi,o₁,o₂⟩ :=
    P.compare w z hw hz hs ((le_div_iff₀ hd).mp hb)
  let a := slope x p q
  obtain ⟨gl,dl⟩ := D.line a ge
  obtain ⟨gs,ds⟩ := D.square gf
  have ht : D.dim (ray a E ⊔ F.prod F) = w + 2*z := by
    rw [D.add gl gs (ray_disjoint a hdis),dl,ds,de,df]
  have r₁ : response (packedLabel E F F enc p q) x = ray a E ⊔ F.prod F :=
    response_packed E F F enc p q hi x P.denominator
  have r₂ : response (packedLabel E H ⊥ enc p q) x =
      (a • Submodule.IsCompl.projection c).graph :=
    (response_packed E H ⊥ enc p q hi x P.denominator).trans (ray_complement a c)
  constructor
  · refine ⟨_,o₁,by rw [r₁,ht],?_⟩
    change distance D a _ = _
    rw [distance,r₁,ht,slice_ray_square,D.U.add ge gf hdis,de,df]
    ring
  · refine ⟨_,o₂,_,r₂,?_⟩
    have ha : a ≠ 0 := div_ne_zero P.numerator P.denominator
    obtain ⟨Q⟩ := P.study _ o₂
    change error D a _ = _
    rw [error_eq D _ _ (r₂ ▸ Q.good), slice_projection ha c, de]

theorem Problem.fixed_sharp (b : ℝ) (lo : 0 ≤ b) (hi : b ≤ 2) :
    IsLeast (fixedDistances D old x (slope x p q) b)
      (1 - min (min b (2-b)) ((h : ℝ) / d)) := by
  let w := min (min b (2-b)) ((h : ℝ) / d)
  have hw : 0 ≤ w := le_min (le_min lo (sub_nonneg.mpr hi))
    (div_nonneg (Nat.cast_nonneg h) (Nat.cast_nonneg d))
  have hu : w ≤ b := (min_le_left _ _).trans (min_le_left _ _)
  have hv : w ≤ 2-b := (min_le_left _ _).trans (min_le_right _ _)
  constructor
  · have hpack := (P.packing (z := (b-w)/2) hw (by linarith) (by linarith)
      (min_le_right _ _)).1
    rw [show w + 2*((b-w)/2) = b by ring] at hpack
    exact hpack
  · rintro r ⟨L,ol,dim,rfl⟩
    obtain ⟨Q⟩ := P.study L ol
    have lb := Q.lower P.positive
    rwa [dim] at lb

theorem Problem.sharp_degree :
    IsLeast (distances D old x (slope x p q)) (1 - min 1 ((h : ℝ) / d)) ∧
    IsLeast (errors D old x (slope x p q)) (1 - min 1 ((h : ℝ) / d)) := by
  have hw : 0 ≤ min 1 ((h : ℝ) / d) :=
    le_min zero_le_one (div_nonneg (Nat.cast_nonneg h) (Nat.cast_nonneg d))
  obtain ⟨⟨L,oL,_,eL⟩,total⟩ := P.packing hw (z := 0) le_rfl
    (by rw [add_zero]; exact min_le_left _ _) (min_le_right _ _)
  refine ⟨⟨⟨L,oL,eL⟩,?_⟩,⟨total,?_⟩⟩
  · rintro r ⟨M,oM,rfl⟩
    obtain ⟨Q⟩ := P.study M oM
    refine le_trans (sub_le_sub_left (min_le_min_right _ ?_) _) (Q.lower P.positive)
    apply min_le_iff.mpr
    rcases le_total (D.dim (response M x)) 1 with u|u
    · exact Or.inl u
    · exact Or.inr (by linarith)
  · rintro r ⟨M,oM,T,tM,rfl⟩
    obtain ⟨Q⟩ := P.study M oM
    exact Q.total_lower P.positive T tM

/-- The exact graph is constructible with budget h precisely above the threshold d. -/
theorem Problem.exact_graph :
    (∃ L, old L ∧ response L x =
      (slope x p q • (LinearMap.id : Module.End K W)).graph) ↔ d ≤ h := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr P.positive
  let a := slope x p q
  let A := a • (LinearMap.id : Module.End K W)
  constructor
  · rintro ⟨L,ol,hl⟩
    obtain ⟨Q⟩ := P.study L ol
    have lb := Q.total_lower P.positive A hl
    have hz : error D a A = 0 := by
      unfold error A
      rw [sub_self, LinearMap.range_zero, D.U.zero]
    have hu : 1 ≤ (h : ℝ) / d := by
      have hv : 1 ≤ min 1 ((h : ℝ) / d) := by linarith only [lb,hz]
      exact hv.trans (min_le_right _ _)
    exact Nat.cast_le.mp (by simpa only [one_mul] using (le_div_iff₀ hd).mp hu :
      (d : ℝ) ≤ (h : ℝ))
  · intro le
    have hu : 1 ≤ (h : ℝ) / d := (le_div_iff₀ hd).mpr (by
      rw [one_mul]
      exact Nat.cast_le.mpr le)
    obtain ⟨L,ol,T,hl,he⟩ := P.sharp_degree.2.1
    obtain ⟨Q⟩ := P.study L ol
    have g : D.good T.graph := hl ▸ Q.good
    rw [min_eq_left hu, error_eq D _ T g] at he
    have full : slice a T.graph = ⊤ := by
      by_contra ne
      have lt := D.U.lt (D.test a g) D.U.top (lt_top_iff_ne_top.mpr ne)
      rw [D.U.one] at lt
      change 1 - D.U.dim (slice a T.graph) = 1 - 1 at he
      linarith only [lt,he]
    have eq : T = A := by
      ext v
      have hv : v ∈ slice a T.graph := by rw [full]; exact Submodule.mem_top
      exact Eq.symm (show a • v = T v from hv)
    exact ⟨L,ol,hl.trans (congrArg LinearMap.graph eq)⟩

#print axioms Problem.packing
#print axioms Problem.fixed_sharp
#print axioms Problem.sharp_degree
#print axioms Problem.exact_graph

end Graviterra.Quant
end
