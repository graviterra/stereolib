import TetraStereo.Combinatorics.UniversalTwistRaw

/-! # Eliminating an angular reference direction at each twisted site -/
namespace TetraStereo.Combinatorics.Universal.Twist
open HexagonStrip UniversalStereo UniversalCarbon
open scoped InnerProductSpace

variable {ι α I : Type}

def sector (xs : List ι) (a : Vec α) (r : ι → Vec α) (q : ℚ) : Formula α :=
  .and (.lt 0 (sqExpr a)) (.and
    (.any xs fun i => .all xs fun j => .le 0 (detExpr a (r i) (r j)))
    (.all xs fun i => .all xs fun j => .and
      (bendTest (.above (-1)) (r i) (r j)) (bendTest (floorBand q) (r i) (r j))))

def narrow (xs : List ι) (a : Vec α) (r : ι → Vec α) : Formula α :=
  .and (.lt 0 (sqExpr a)) (.all xs fun i => .all xs fun j =>
    .lt 0 (innerExpr (r i) (r j)))

theorem sector_iff [Fintype ι] [Nonempty ι] (xs : List ι) (full : ∀ i, i ∈ xs)
    (ρ : α → ℝ) (a : Vec α) (r : ι → Vec α) (q : ℚ)
    (orth : ∀ i, ⟪Vec.realize ρ a,Vec.realize ρ (r i)⟫_ℝ = 0) :
    (sector xs a r q).Holds ρ ↔ Good (Vec.realize ρ a) (fun i => Vec.realize ρ (r i)) q := by
  rw [raw_iff orth]
  simp [sector,Formula.holds_any,full,bendTest_iff,Anchor,Meets,sq_pos_iff]

theorem narrow_iff [Fintype ι] [Nonempty ι] (xs : List ι) (full : ∀ i, i ∈ xs)
    (ρ : α → ℝ) (a : Vec α) (r : ι → Vec α)
    (orth : ∀ i, ⟪Vec.realize ρ a,Vec.realize ρ (r i)⟫_ℝ = 0) :
    (narrow xs a r).Holds ρ ↔ ∃ t, 1/2 < t ∧
      Good (Vec.realize ρ a) (fun i => Vec.realize ρ (r i)) t := by
  rw [raw_strict orth]
  simp [narrow,full,sq_pos_iff]

theorem transverse (a v : V) : ⟪a,cp a v⟫_ℝ = 0 := by
  simp [cp,PiLp.inner_apply,Fin.sum_univ_succ]; ring

/-- Directed arms encode the four signs without a drawing convention.
The caller supplies the two references and their complementary carriers. -/
structure Site (I : Type) where
  a : I
  b : I
  l₀ : I
  l₁ : I
  r₀ : I
  r₁ : I
  deriving Repr, DecidableEq

namespace Site

def arms (s : Site I) (g : Geometry) : Fin 4 → I × I :=
  ![(s.a,s.l₀), (s.l₁,s.a),
    if g = .Z then (s.b,s.r₀) else (s.r₀,s.b),
    if g = .Z then (s.r₁,s.b) else (s.b,s.r₁)]

noncomputable def normals (s : Site I) (g : Geometry) (p : I → V) (i : Fin 4) :=
  cp (p s.b-p s.a) (p (s.arms g i).2-p (s.arms g i).1)

def expressions (s : Site I) (g : Geometry) (v : I → Vec α) (i : Fin 4) :=
  crossExpr (minus (v s.b) (v s.a))
    (minus (v (s.arms g i).2) (v (s.arms g i).1))

theorem normal_eval (s : Site I) (g : Geometry) (v : I → Vec α) (ρ : α → ℝ) (i) :
    Vec.realize ρ (s.expressions g v i) =
    s.normals g (fun k => Vec.realize ρ (v k)) i := by
  simp [expressions,normals,realize_cross]

end Site

inductive Target where
  | atLeast (q : ℚ)
  | strict45
  deriving Repr, DecidableEq

structure Request (I : Type) where
  site : Site I
  order : Geometry
  target : Target
  deriving Repr, DecidableEq

namespace Request

def Holds (p : I → V) (c : Request I) : Prop :=
  let a := p c.site.b-p c.site.a
  let r := c.site.normals c.order p
  match c.target with
  | .atLeast q => Good a r q
  | .strict45 => ∃ q, 1/2 < q ∧ Good a r q

def test (v : I → Vec α) (c : Request I) : Formula α :=
  let a := minus (v c.site.b) (v c.site.a)
  let r := c.site.expressions c.order v
  match c.target with
  | .atLeast q => sector (List.finRange 4) a r q
  | .strict45 => narrow (List.finRange 4) a r

theorem test_iff (v : I → Vec α) (ρ : α → ℝ) (c : Request I) :
    (c.test v).Holds ρ ↔ c.Holds (fun i => Vec.realize ρ (v i)) := by
  obtain ⟨s,g,t⟩ := c
  have o (i) : ⟪Vec.realize ρ (minus (v s.b) (v s.a)),
      Vec.realize ρ (s.expressions g v i)⟫_ℝ = 0 := by
    rw [Site.normal_eval,realize_minus]
    exact transverse ..
  cases t <;> simp only [test,Holds,sector_iff _ List.mem_finRange ρ _ _ _ o,
    narrow_iff _ List.mem_finRange ρ _ _ o,Site.normal_eval,realize_minus]

end Request

assert_kernel_only sector_iff
assert_kernel_only narrow_iff
assert_kernel_only Request.test_iff
end TetraStereo.Combinatorics.Universal.Twist
