import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Tactic.Abel
import TetraStereo.KernelOnly

/-! # Symmetry and multiplication in the second-derivative argument

The defect equations on four points give full symmetry, even though neither
the original map nor its first differences are assumed linear. Separating
linear tests let the generator formula descend to a bilinear multiplication.
-/

namespace TetraStereo.Combinatorics.ContactWedge

local notation "K" => ZMod 2
variable {X Q R : Type*} [AddCommGroup X] [AddCommGroup Q] [Module K Q]

/-- Second difference at the origin. -/
def phi {V : Type*} [AddCommGroup V] (f : X → V) (x y : X) : V :=
  f (x + y) + f x + f y + f 0

private theorem twice {V : Type*} [AddCommGroup V] [Module K V] (v : V) : v + v = 0 := by
  rw [← two_smul K, show (2 : K) = 0 by decide, zero_smul]

omit [Module K Q] in
theorem phi_comm (G : X → Q) (x y : X) : phi G x y = phi G y x := by
  unfold phi
  rw [add_comm x y]
  abel

theorem cocycle (G : X → Q) (x y z : X) :
    phi G (x + y) z + phi G x y = phi G x (y + z) + phi G y z := by
  unfold phi
  rw [add_assoc x y z]
  have h : G (x + y) + G (x + y) = G (y + z) + G (y + z) := by rw [twice, twice]
  calc
    _ = G (x + y + z) + G x + G y + G z + G 0 + G 0 + (G (x + y) + G (x + y)) := by
      rw [add_assoc x y z]
      abel
    _ = _ := by rw [h, add_assoc x y z]; abel

/-- Each pair difference of the dual-valued map annihilates the four-point
sum for every plane containing that pair. On binary inputs the fourth
point is x+y+z. -/
structure Defect (G : X → Q) (m : X → Q →ₗ[K] K) : Prop where
  zero : m 0 = 0
  plane : ∀ x y z, m x (G (x + y + z) + G z + (G x + G y)) =
    m y (G (x + y + z) + G z + (G x + G y))

variable {G : X → Q} {m : X → Q →ₗ[K] K}

theorem Defect.direction (h : Defect G m) (x y z : X) :
    m x (phi G (x + y) z) = m y (phi G (x + y) z) := by
  have e : phi G (x + y) z =
      G (x + y + z) + G z + (G x + G y) + (G (x + y + 0) + G 0 + (G x + G y)) := by
    rw [add_zero]
    unfold phi
    symm
    calc
      _ = G (x + y + z) + G (x + y) + G z + G 0 + ((G x + G y) + (G x + G y)) := by abel
      _ = _ := by rw [twice, add_zero]
  rw [e, map_add, h.plane x y z, h.plane x y 0, ← map_add]

theorem Defect.radical (h : Defect G m) (x z : X) : m x (phi G x z) = 0 := by
  simpa [h.zero] using h.direction x 0 z

theorem Defect.translate (h : Defect G m) (x y z : X) :
    m x (phi G (x + y) z) = m x (phi G y z) := by
  have e := congrArg (m x) (cocycle G x y z)
  simpa only [map_add, h.radical, add_zero, zero_add] using e

/-- FR2. Together with symmetry of phi this generates all six permutations. -/
theorem Defect.swap (h : Defect G m) (x y z : X) :
    m x (phi G y z) = m y (phi G x z) := by
  rw [← h.translate x y z, h.direction, add_comm x y, h.translate]

/-- Move a product from one argument of the symmetric form to another. -/
theorem Defect.transfer (h : Defect G m) (x y z w : X) :
    phi m x y (phi G z w) =
      m x (phi G z (y + w) + phi G z y + phi G z w) := by
  have e : phi G (x + y) w + phi G x w + phi G y w =
      phi G x (y + w) + phi G x y + phi G x w := by
    calc
      _ = (phi G (x + y) w + phi G x y) + phi G x y + phi G x w + phi G y w := by
        rw [add_assoc (phi G (x + y) w) (phi G x y), twice, add_zero]
      _ = _ := by
        rw [cocycle]
        conv_rhs => rw [← add_zero (phi G x (y + w)), ← twice (phi G y w)]
        abel
  calc
    _ = m z (phi G (x + y) w + phi G x w + phi G y w) := by
      change (m (x + y) + m x + m y + m 0) (phi G z w) = _
      simp only [LinearMap.add_apply, h.zero, add_zero,
        map_add, h.swap (x + y) z w, h.swap x z w, h.swap y z w]
    _ = _ := by rw [e]; simp only [map_add, h.swap z x]

variable [AddCommGroup R] [Module K R] {e : X → R}

omit [AddCommGroup X] in
private theorem extendTests {V W I : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (spans : Submodule.span K (Set.range e) = ⊤)
    (f : X → V) (test : I → V →ₗ[K] W) (obs : I → R →ₗ[K] W)
    (sep : ∀ a b, (∀ i, test i a = test i b) → a = b)
    (law : ∀ x i, test i (f x) = obs i (e x)) :
    ∃ F : R →ₗ[K] V, ∀ x, F (e x) = f x := by
  have ex : ∀ a : R, ∃ b : V, ∀ i, test i b = obs i a := by
    intro a
    have h : a ∈ Submodule.span K (Set.range e) := by rw [spans]; trivial
    induction h using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨x, rfl⟩ := hv
      exact ⟨f x, law x⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ ha hb =>
      obtain ⟨a, ha⟩ := ha
      obtain ⟨b, hb⟩ := hb
      exact ⟨a + b, by intro i; rw [map_add, ha, hb, map_add]⟩
    | smul r _ _ ha =>
      obtain ⟨a, ha⟩ := ha
      exact ⟨r • a, by intro i; rw [map_smul, ha, map_smul]⟩
  choose F spec using ex
  refine ⟨{ toFun := F
            map_add' := fun a b => sep _ _ (by intro i; rw [spec, map_add, map_add, spec, spec])
            map_smul' := fun r a => sep _ _ (by intro i; simp only [spec, map_smul, RingHom.id_apply]) },
    fun x => sep _ _ (fun i => (spec (e x) i).trans (law x i).symm)⟩

omit [AddCommGroup X] in
private theorem extGen {V : Type*} [AddCommGroup V] [Module K V]
    (spans : Submodule.span K (Set.range e) = ⊤) (f g : R →ₗ[K] V)
    (h : ∀ x, f (e x) = g (e x)) : f = g := by
  apply LinearMap.ext
  intro a
  have ha : a ∈ Submodule.span K (Set.range e) := by rw [spans]; trivial
  induction ha using Submodule.span_induction with
  | mem v hv => obtain ⟨x, rfl⟩ := hv; exact h x
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [map_add, h₁, h₂, map_add]
  | smul _ _ _ h₁ => rw [map_smul, h₁, map_smul]

private def atPoint {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] (v : V) : (V →ₗ[K] W) →ₗ[K] W where
  toFun f := f v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {I : Type*} {T : I → R →ₗ[K] Q →ₗ[K] K}

/-- The separating tests on the quotient are indexed by defect maps and
second differences. -/
def Separates (G : X → Q) (T : I → R →ₗ[K] Q →ₗ[K] K) : Prop :=
  ∀ a b, (∀ i z w, T i a (phi G z w) = T i b (phi G z w)) → a = b

/-- FR3. The right hand side on generators defines a bilinear product. -/
theorem multiplication (spans : Submodule.span K (Set.range e) = ⊤)
    (sep : Separates G T) (defects : ∀ i, Defect G (fun x => T i (e x))) :
    ∃ P : R →ₗ[K] R →ₗ[K] R, ∀ x y, P (e x) (e y) = phi e x y := by
  have partialProd : ∀ y, ∃ p : R →ₗ[K] R, ∀ x, p (e x) = phi e x y := by
    intro y
    refine extendTests spans (fun x => phi e x y)
      (fun t : I × X × X => (atPoint (phi G t.2.1 t.2.2)).comp (T t.1))
      (fun t => (atPoint (phi G t.2.1 (y + t.2.2) + phi G t.2.1 y +
        phi G t.2.1 t.2.2)).comp (T t.1)) ?_ ?_
    · exact fun a b h => sep a b (fun i z w => h (i, z, w))
    · rintro x ⟨i, z, w⟩
      change T i (phi e x y) (phi G z w) = T i (e x) _
      rw [← (defects i).transfer x y z w]
      simp only [phi, map_add]
  choose p hp using partialProd
  obtain ⟨P, hP⟩ := extendTests spans p (fun x => atPoint (e x)) p
    (extGen spans) (fun x y => (hp x y).trans ((phi_comm e y x).trans (hp y x).symm))
  exact ⟨P, fun x y => by rw [hP, hp, phi_comm]⟩

variable {A : R →ₗ[K] Q →ₗ[K] K} {P : R →ₗ[K] R →ₗ[K] R}
  {Θ : R →ₗ[K] R →ₗ[K] R →ₗ[K] K}

/-- Descent of the trilinear form along the spanning family. -/
theorem trilinear (spans : Submodule.span K (Set.range e) = ⊤)
    (h : Defect G (fun x => A (e x))) :
    ∃ Θ : R →ₗ[K] R →ₗ[K] R →ₗ[K] K, ∀ x y z, Θ (e x) (e y) (e z) = A (e x) (phi G y z) := by
  let f := fun x y => (atPoint (phi G y x)).comp A
  have partialForm : ∀ x, ∃ p : R →ₗ[K] R →ₗ[K] K, ∀ y, p (e y) = f x y := by
    intro x
    exact extendTests spans (f x) (fun z => atPoint (e z)) (f x) (extGen spans)
      (fun y z => h.swap z y x)
  choose p hp using partialForm
  obtain ⟨B, hB⟩ := extendTests spans p (fun z => atPoint (e z)) p (extGen spans)
    (fun x y => by
      change p x (e y) = p y (e x)
      rw [hp, hp]
      unfold f
      rw [phi_comm G x y])
  refine ⟨B, fun x y z => ?_⟩
  rw [hB, hp]
  change A (e z) (phi G y x) = _
  rw [phi_comm G y x, h.swap z x y, phi_comm G z y]

omit [AddCommGroup X] in
private theorem onGenerators (spans : Submodule.span K (Set.range e) = ⊤)
    {p : R → Prop} (gen : ∀ x, p (e x)) (zero : p 0)
    (add : ∀ a b, p a → p b → p (a + b)) (smul : ∀ (c : K) a, p a → p (c • a)) :
    ∀ a, p a := by
  intro a
  have ha : a ∈ Submodule.span K (Set.range e) := by rw [spans]; trivial
  induction ha using Submodule.span_induction with
  | mem v hv => obtain ⟨x, rfl⟩ := hv; exact gen x
  | zero => exact zero
  | add _ _ _ _ h₁ h₂ => exact add _ _ h₁ h₂
  | smul _ _ _ h₁ => exact smul _ _ h₁

/-- FR4. Products can be transferred between slots on the whole quotient. -/
theorem invariant (spans : Submodule.span K (Set.range e) = ⊤)
    (h : Defect G (fun x => A (e x))) (he : e 0 = 0)
    (prod : ∀ x y, P (e x) (e y) = phi e x y)
    (form : ∀ x y z, Θ (e x) (e y) (e z) = A (e x) (phi G y z))
    (a b c d : R) : Θ (P a b) c d = Θ c a (P b d) := by
  induction a using onGenerators spans <;> try solve | simp_all
  case gen x =>
    induction b using onGenerators spans <;> try solve | simp_all
    case gen y =>
      induction c using onGenerators spans <;> try solve | simp_all
      case gen z =>
        induction d using onGenerators spans <;> try solve | simp_all
        case gen w =>
          have ht := h.transfer x y z w
          have pe : ∀ u v, phi e u v = e (u + v) + e u + e v := by simp [phi, he]
          simp only [prod, pe, map_add, LinearMap.add_apply, form, h.swap z x]
          simp only [phi, he, map_zero, add_zero, LinearMap.add_apply] at ht
          simpa only [phi, map_add] using ht

theorem commutative (spans : Submodule.span K (Set.range e) = ⊤)
    (prod : ∀ x y, P (e x) (e y) = phi e x y)
    (a b : R) : P a b = P b a := by
  induction a using onGenerators spans <;> try solve | simp_all
  case gen x =>
    induction b using onGenerators spans <;> try solve | simp_all
    case gen y => rw [prod, prod, phi_comm]

theorem square_zero (spans : Submodule.span K (Set.range e) = ⊤)
    (prod : ∀ x y, P (e x) (e y) = phi e x y)
    (binary : ∀ x : X, x + x = 0) (a : R) : P a a = 0 := by
  induction a using onGenerators spans with
  | gen x =>
    rw [prod]
    unfold phi
    rw [binary, add_assoc (e 0) (e x), twice, add_zero, twice]
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, ha, hb, zero_add, add_zero,
      commutative spans prod a b, twice]
  | smul c a ha => simp [ha]

theorem associative (spans : Submodule.span K (Set.range e) = ⊤)
    (prod : ∀ x y, P (e x) (e y) = phi e x y) (he : e 0 = 0)
    (a b c : R) : P (P a b) c = P a (P b c) := by
  induction a using onGenerators spans <;> try solve | simp_all
  case gen x =>
    induction b using onGenerators spans <;> try solve | simp_all
    case gen y =>
      induction c using onGenerators spans <;> try solve | simp_all
      case gen z =>
        have pe : ∀ u v, phi e u v = e (u + v) + e u + e v := by simp [phi, he]
        rw [prod, prod, pe, pe]
        simp only [map_add, LinearMap.add_apply, prod]
        calc
          _ = (phi e (x + y) z + phi e x y) + phi e x y + phi e x z + phi e y z := by
            rw [add_assoc (phi e (x + y) z) (phi e x y), twice, add_zero]
          _ = _ := by
            rw [cocycle]
            conv_rhs => rw [← add_zero (phi e x (y + z)), ← twice (phi e y z)]
            abel

end TetraStereo.Combinatorics.ContactWedge
assert_kernel_only TetraStereo.Combinatorics.ContactWedge.phi_comm
assert_kernel_only TetraStereo.Combinatorics.ContactWedge.cocycle
assert_kernel_only TetraStereo.Combinatorics.ContactWedge.Defect.direction
assert_kernel_only TetraStereo.Combinatorics.ContactWedge.Defect.radical
assert_kernel_only TetraStereo.Combinatorics.ContactWedge.Defect.translate
assert_kernel_only TetraStereo.Combinatorics.ContactWedge.Defect.swap
assert_kernel_only TetraStereo.Combinatorics.ContactWedge.Defect.transfer
assert_kernel_only TetraStereo.Combinatorics.ContactWedge.multiplication
assert_kernel_only TetraStereo.Combinatorics.ContactWedge.trilinear
assert_kernel_only TetraStereo.Combinatorics.ContactWedge.invariant
assert_kernel_only TetraStereo.Combinatorics.ContactWedge.commutative
assert_kernel_only TetraStereo.Combinatorics.ContactWedge.square_zero
assert_kernel_only TetraStereo.Combinatorics.ContactWedge.associative
