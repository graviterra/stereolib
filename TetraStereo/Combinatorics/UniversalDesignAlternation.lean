import TetraStereo.Combinatorics.UniversalDesignBits
import TetraStereo.Combinatorics.UniversalDesignReadout

/-!
# A single missing E answer represents a real universal quantifier

Each global real has one shared length between one and two. Its value
inside each drawing is private but uniquely fixed by that length. A Z
drawing witnesses validity, E witnesses a counterexample. This proves
the reduction at the polynomial formula level, before angular placement.
-/
namespace TetraStereo.Combinatorics.Universal.Design.Alternation
open UniversalStereo Readout

def chart (r x : ℝ) : Prop :=
  1 < r ∧ r < 2 ∧ x * (r-1) * (2-r) = 2*r - 3

theorem represents (x : ℝ) : ∃ r, chart r x := by
  let f (r : ℝ) := 2*r - 3 - x * (r-1) * (2-r)
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨r,h,e⟩ := intermediate_value_Ioo (by norm_num : (1:ℝ) ≤ 2)
    hc.continuousOn (show (0:ℝ) ∈ Set.Ioo (f 1) (f 2) from
      ⟨by norm_num [f],by norm_num [f]⟩)
  exact ⟨r,h.1,h.2,(sub_eq_zero.mp e).symm⟩

theorem same {r x y : ℝ} (a : chart r x) (b : chart r y) : x = y :=
  mul_right_cancel₀ (sub_pos.mpr a.1).ne'
    (mul_right_cancel₀ (sub_pos.mpr a.2.1).ne' (a.2.2.trans b.2.2.symm))

/-- Suppressing a zero of a polynomial by one equality at the readout. -/
theorem selector (g : Geometry) (p : ℝ) :
    (∃ t : ℝ, (t = 1 ∨ t = -1) ∧ reading g t ∧ (1-t)*p = 0) ↔
      (g = .Z ∨ p = 0) := by
  cases g
  · exact iff_of_true ⟨1,Or.inl rfl,(reading_iff ..).mpr one_pos,by ring⟩ (Or.inl rfl)
  simp only [reading_iff,Geometry.sense,Sense.accepts,reduceCtorEq,false_or]
  constructor
  · rintro ⟨t,rfl|rfl,h,e⟩ <;> linarith
  rintro rfl
  exact ⟨-1,Or.inr rfl,by norm_num,by ring⟩

variable {I J : Type}
def targets : Table Geometry
  | .Z => some true
  | .E => some false

def family (is : List I) (φ : Formula (I ⊕ J)) : Family (I ⊕ J) I Geometry :=
  fun g =>
    let links : Formula ((I ⊕ J) ⊕ I) := .all is fun i =>
      let r := Expr.var (Sum.inr i)
      let x := Expr.var (Sum.inl (Sum.inl i))
      .and (.lt 1 r) (.and (.lt r 2) (.eq (x * (r-1) * (2-r)) (2*r - 3)))
    links.and (if g = .Z then .top else (φ.rename Sum.inl).not)

variable (φ : Formula (I ⊕ J)) {is : List I} (hi : ∀ i, i ∈ is)
include hi

theorem possible_at (g : Geometry) (r : I → ℝ) :
    possible (family is φ) r g ↔
      ∃ x : I → ℝ, (∀ i, chart (r i) (x i)) ∧
        ∃ y : J → ℝ, g = .Z ∨ ¬ φ.Holds (Sum.elim x y) := by
  have spec (a : I ⊕ J → ℝ) :
      (family is φ g).Holds (Sum.elim a r) ↔
        (∀ i, chart (r i) (a (.inl i))) ∧ (g = .Z ∨ ¬φ.Holds a) := by
    have e : Sum.elim a r ∘ Sum.inl = a := rfl
    cases g <;> simp [family,hi,chart,Formula.holds_rename,e]
  simp only [possible,spec]
  constructor
  · rintro ⟨a,h,v⟩
    refine ⟨a ∘ Sum.inl,h,a ∘ Sum.inr,?_⟩
    rwa [show Sum.elim (a ∘ Sum.inl) (a ∘ Sum.inr) = a by funext k; cases k <;> rfl]
  rintro ⟨x,h,y,g⟩
  exact ⟨Sum.elim x y,h,g⟩

theorem at_design (r : I → ℝ) :
    fits (family is φ) .top targets r ↔
      ∃ x, (∀ i, chart (r i) (x i)) ∧ ∀ y, φ.Holds (Sum.elim x y) := by
  constructor
  · rintro ⟨_,h⟩
    have good := (h .Z true rfl).mpr rfl
    obtain ⟨x,hx,_⟩ := (possible_at φ hi .Z r).mp good
    refine ⟨x,hx,fun y => ?_⟩
    by_contra e
    exact Bool.false_ne_true ((h .E false rfl).mp
      ((possible_at φ hi .E r).mpr ⟨x,hx,y,Or.inr e⟩))
  rintro ⟨x,hx,ok⟩
  refine ⟨trivial,?_⟩
  rintro (_|_) b eq <;> cases eq
  · exact iff_of_true ((possible_at φ hi .Z r).mpr ⟨x,hx,fun _ => 0,Or.inl rfl⟩) rfl
  refine iff_of_false ?_ Bool.false_ne_true
  intro bad
  obtain ⟨a,ha,y,e|e⟩ := (possible_at φ hi .E r).mp bad
  · cases e
  have : a = x := funext fun i => same (ha i) (hx i)
  subst a
  exact e (ok y)

theorem alternation :
    (∃ r, fits (family is φ) .top targets r) ↔ ∃ x, ∀ y, φ.Holds (Sum.elim x y) := by
  simp only [at_design φ hi]
  constructor
  · rintro ⟨_,x,_,h⟩
    exact ⟨x,h⟩
  rintro ⟨x,h⟩
  choose r hr using fun i => represents (x i)
  exact ⟨r,x,hr,h⟩

theorem online [DecidableEq I] [DecidableEq J]
    {xs : List (I ⊕ J)} (hx : ∀ j, j ∈ xs) :
    (run xs is [.Z,.E] (family is φ) .top targets).out = true ↔
      ∃ x, ∀ y, φ.Holds (Sum.elim x y) :=
  (run_spec _ _ _ hx hi (by intro g; cases g <;> simp)).1.trans (alternation φ hi)

assert_kernel_only represents
assert_kernel_only same
assert_kernel_only selector
assert_kernel_only possible_at
assert_kernel_only at_design
assert_kernel_only alternation
assert_kernel_only online
end TetraStereo.Combinatorics.Universal.Design.Alternation
