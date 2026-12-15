import TetraStereo.Combinatorics.UniversalOrbitGeometrySignCuts

/-!
# Constructive marked handedness for domains given by finite rational polynomial formulas

No closure under any group action is assumed. Each cut is checked
against all proper matches and all inverted matches, with both poses
in the chiral locus. Testing just one pose per component would miss
matches between particular poses in different components.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror
open UniversalStereo

variable {α I : Type}

def agreeF (a b : Formula α) := (a.imp b).and (b.imp a)

def conditionF (g d r : Formula (α ⊕ α)) (q : Formula α) :=
  let left := q.rename (β := α ⊕ α) Sum.inl
  let right := q.rename (β := α ⊕ α) Sum.inr
  g.imp ((d.imp (agreeF left right)).and (r.imp (agreeF left right.not)))

def verifyCut [DecidableEq α] (xs : List α) (g : Formula α)
    (d r : Formula (α ⊕ α)) (q : Formula α) :=
  let both : Formula (α ⊕ α) := (g.rename Sum.inl).and (g.rename Sum.inr)
  !(decideSat (copies xs) (conditionF both d r q).not)

def solveCuts [DecidableEq α] (xs : List α) (g : Formula α) (d r : Formula (α ⊕ α)) :=
  (cuts xs g).find? (verifyCut xs g d r)

variable [DecidableEq I]

def locusF (atoms : List I) (m : Marking I) (φ : Formula (XYZ I)) :=
  φ.and (selfF (mirrorF atoms m)).not

def solve (atoms : List I) (m : Marking I) (φ : Formula (XYZ I)) :=
  solveCuts (coordinates atoms) (locusF atoms m φ) (compareF atoms m false) (mirrorF atoms m)

theorem agreeF_iff (a b : Formula α) (x : α → ℝ) :
    (agreeF a b).Holds x ↔ (a.Holds x ↔ b.Holds x) := by
  simp only [agreeF,Formula.Holds,Formula.holds_imp,iff_iff_implies_and_implies]

theorem verifyCut_iff [DecidableEq α] {xs : List α} (full : ∀ i, i ∈ xs)
    (g : Formula α) (d r : Formula (α ⊕ α)) (q : Formula α) :
    verifyCut xs g d r q = true ↔
    ∀ x ∈ domain g, ∀ y ∈ domain g,
      (d.Holds (Sum.elim y x) → (q.Holds y ↔ q.Holds x)) ∧
      (r.Holds (Sum.elim y x) → (q.Holds y ↔ ¬ q.Holds x)) := by
  simp only [verifyCut,Bool.not_eq_true',← Bool.not_eq_true,decideSat_iff _ _ (copies_full full),
    Formula.Sat,Formula.Holds,not_exists,not_not]
  have rule (x y : α → ℝ) : (conditionF ((g.rename Sum.inl).and (g.rename Sum.inr)) d r q
      ).Holds (Sum.elim y x) ↔ (g.Holds y ∧ g.Holds x →
        (d.Holds (Sum.elim y x) → (q.Holds y ↔ q.Holds x)) ∧
        (r.Holds (Sum.elim y x) → (q.Holds y ↔ ¬ q.Holds x))) := by
    simp only [conditionF,Formula.holds_imp,Formula.Holds,agreeF_iff,Formula.holds_rename]
    rfl
  constructor
  · exact fun h x hx y hy => (rule x y).mp (h _) ⟨hy,hx⟩
  intro h z
  have e : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by funext i; cases i <;> rfl
  rw [e,rule]
  exact fun p => h _ p.2 _ p.1

variable {atoms : List I} (full : ∀ i, i ∈ atoms) (m : Marking I) (φ : Formula (XYZ I))
include full

theorem locusF_domain : domain (locusF atoms m φ) = locus m (domain φ) := by
  ext u
  simp only [locusF,locus,domain,Set.mem_setOf,Formula.Holds,selfF_iff,mirrorF_iff full,Chiral,ne_eq]

theorem sign_check (q : Formula (XYZ I)) :
    verifyCut (coordinates atoms) (locusF atoms m φ) (compareF atoms m false) (mirrorF atoms m) q =
      true ↔ ∀ x ∈ locus m (domain φ), ∀ y ∈ locus m (domain φ),
      (orbit m false y = orbit m false x → (q.Holds y ↔ q.Holds x)) ∧
      (orbit m false y = orbit m false (-x) → (q.Holds y ↔ ¬ q.Holds x)) := by
  simp only [verifyCut_iff (covers_coordinates _ full),locusF_domain full,compareF_iff full,
    mirrorF_iff full]

variable [Fintype I]

theorem solve_some {q : Formula (XYZ I)} (ok : solve atoms m φ = some q) :
    Pseudoscalar m (locus m (domain φ)) (paint q) ∧
      ∀ x, paint q x = 1 ∨ paint q x = -1 := by
  unfold solve solveCuts at ok
  have h := (sign_check full m φ q).mp (List.find?_some ok)
  refine ⟨⟨?_,fun x hx y hy e => (paint_same q x y).mpr ((h x hx y hy).1 e.symm),
    fun x hx y hy e => (paint_flip q x y).mpr ((h x hx y hy).2 e)⟩,paint_unit q⟩
  haveI : LocPathConnectedSpace (domain (locusF atoms m φ)) := by
    rw [locusF_domain full]
    exact locus_locPath full m φ
  rw [← locusF_domain full m φ]
  exact cut_continuous (covers_coordinates _ full) (List.mem_of_find?_eq_some ok)

theorem solve_iff : (solve atoms m φ).isSome = true ↔
    ∃ f, Pseudoscalar m (locus m (domain φ)) f ∧ ∀ x ∈ locus m (domain φ), f x ≠ 0 := by
  constructor
  · intro h
    obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨p,unit⟩ := solve_some full m φ hq
    refine ⟨_,p,fun x _ => ?_⟩
    rcases unit x with e|e <;> simp [e]
  rintro ⟨f,p,nz⟩
  have c := p.continuous
  have ok := nz
  rw [← locusF_domain full m φ] at c ok
  obtain ⟨q,hq,h⟩ := cuts_capture (covers_coordinates _ full) c ok
  rw [locusF_domain full] at h
  apply Option.isSome_iff_ne_none.mpr
  intro none
  unfold solve solveCuts at none
  apply List.find?_eq_none.mp none q hq
  apply (sign_check full m φ q).mpr
  intro x hx y hy
  rw [h x hx,h y hy]
  constructor
  · intro e
    rw [p.invariant x hx y hy e.symm]
  intro e
  rw [p.reverse x hx y hy e]
  rw [neg_pos,not_lt]
  exact ⟨fun h => h.le,fun h => lt_of_le_of_ne h (nz x hx)⟩

assert_kernel_only agreeF_iff
assert_kernel_only verifyCut_iff
assert_kernel_only locusF_domain
assert_kernel_only sign_check
assert_kernel_only solve_some
assert_kernel_only solve_iff

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror
