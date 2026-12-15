import Lean.Elab.Tactic.Omega
import TetraStereo.KernelOnly

/-! # Residue representatives and exact integral equations

The convexity hypothesis is used only at integral points one m-th of the
way from a representative to a congruent point. No finiteness of the
coordinate type or bounds on the coordinate values are required.
-/

namespace TetraStereo.Combinatorics.ContactResidueDescent

variable {I : Type}

def Congruent (m : Int) (x y : I → Int) : Prop :=
  ∀ i, x i % m = y i % m

def Section (m : Int) (x y z : I → Int) : Prop :=
  ∀ i, m * z i = x i + (m - 1) * y i

def Closed (m : Int) (C : (I → Int) → Prop) : Prop :=
  ∀ x y, C x → C y → Congruent m x y → ∃ z, C z ∧ Section m x y z

/-- A nonzero integral value cannot be divided by the same factor forever. -/
theorem descent {X : Type} (m : Int) (hm : 2 ≤ m)
    (C : X → Prop) (f : X → Int)
    (step : ∀ x, C x → ∃ y, C y ∧ f x = m * f y) :
    ∀ x, C x → f x = 0 := by
  have bound : ∀ n : Nat, ∀ x, C x → (f x).natAbs ≤ n → f x = 0 := by
    intro n
    induction n with
    | zero => intro x _ hx; omega
    | succ n ih =>
      intro x cx hx
      obtain ⟨y, cy, h⟩ := step x cx
      have le : 2 ≤ m.natAbs := by omega
      have lower := Nat.mul_le_mul_right (f y).natAbs le
      rw [h, Int.natAbs_mul] at hx
      have hy := ih y cy (by omega)
      rw [h, hy, Int.mul_zero]
  exact fun x hx => bound (f x).natAbs x hx (Nat.le_refl _)

/-- An integral affine law holding on one feasible representative per
occupied residue holds on the entire feasible set. -/
theorem representative_law (m : Int) (hm : 2 ≤ m)
    (C A : (I → Int) → Prop) (closed : Closed m C)
    (cover : ∀ x, C x → ∃ y, C y ∧ A y ∧ Congruent m x y)
    (f : (I → Int) → Int)
    (aff : ∀ x y z, Section m x y z → m * f z = f x + (m - 1) * f y)
    (zero : ∀ y, C y → A y → f y = 0) :
    ∀ x, C x → f x = 0 := by
  apply descent m hm
  intro x cx
  obtain ⟨y, cy, ay, h⟩ := cover x cx
  obtain ⟨z, cz, hz⟩ := closed x y cx cy h
  refine ⟨z, cz, ?_⟩
  have eq := aff x y z hz
  rw [zero y cy ay, Int.mul_zero, Int.add_zero] at eq
  exact eq.symm

/-- Common parity forces common coordinates on any midpoint-closed
feasible set containing the all-zero and all-one words. -/
theorem diagonal_iff (C : (I → Int) → Prop) (closed : Closed 2 C)
    (zero : C (fun _ => 0)) (one : C (fun _ => 1)) :
    (∀ x, C x → ∀ i j, x i % 2 = x j % 2) ↔
      (∀ x, C x → ∀ i j, x i = x j) := by
  constructor
  · intro parity x cx i j
    let A : (I → Int) → Prop := fun y => ∀ a b, y a = y b
    have cover : ∀ v, C v → ∃ y, C y ∧ A y ∧ Congruent 2 v y := by
      intro v cv
      by_cases h : v i % 2 = 0
      · exact ⟨fun _ => 0, zero, fun _ _ => rfl, fun a => (parity v cv a i).trans h⟩
      · have e : v i % 2 = 1 := by omega
        exact ⟨fun _ => 1, one, fun _ _ => rfl, fun a => (parity v cv a i).trans e⟩
    have law := representative_law 2 (by decide) C A closed cover
      (fun y => y i - y j)
      (by
        intro u v z s
        have left := s i
        have right := s j
        dsimp only
        omega)
      (by
        intro y _ ay
        dsimp only
        rw [ay i j, Int.sub_self]) x cx
    dsimp only at law
    omega
  · intro h x cx i j
    rw [h x cx i j]

/-- A bounded product of integer intervals respects integral midpoints,
even with different bounds on every coordinate. -/
theorem box_closed (lo hi : I → Int) (P : (I → Int) → Prop)
    (closed : Closed 2 P) :
    Closed 2 (fun x => P x ∧ ∀ i, lo i ≤ x i ∧ x i ≤ hi i) := by
  rintro x y ⟨px, bx⟩ ⟨py, by'⟩ h
  obtain ⟨z, pz, mid⟩ := closed x y px py h
  refine ⟨z, ⟨pz, ?_⟩, mid⟩
  intro i
  have a := bx i
  have b := by' i
  have c := mid i
  omega

assert_kernel_only TetraStereo.Combinatorics.ContactResidueDescent.descent
assert_kernel_only TetraStereo.Combinatorics.ContactResidueDescent.representative_law
assert_kernel_only TetraStereo.Combinatorics.ContactResidueDescent.diagonal_iff
assert_kernel_only TetraStereo.Combinatorics.ContactResidueDescent.box_closed

end TetraStereo.Combinatorics.ContactResidueDescent
