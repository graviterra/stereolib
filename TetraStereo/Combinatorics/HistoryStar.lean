import Mathlib.Logic.Equiv.Basic

/-! Nonlinear charts on a control cube. The main fiber has an affine
permutation. Each satellite may show completely different data.
We retain constants, so the equality also holds modulo constants. -/
namespace Graviterra.HistoryStar
variable {C D : Type}
abbrev Bits (D : Type) := D → Bool
abbrev Sample (C D : Type) := Sum (Bits D) C

def tri (x y z : Bits D) : Bits D :=
  fun j => Bool.xor (Bool.xor (x j) (y j)) (z j)

def Aff (f : Bits D → Bool) : Prop :=
  ∀ x y z, f (tri x y z) = Bool.xor (Bool.xor (f x) (f y)) (f z)

structure Chart (C D : Type) where
  data : Bits D ≃ Bits D
  linear : ∀ x y z, data (tri x y z) = tri (data x) (data y) (data z)
  sat : C → Bits D
  -- Indexed by preimages under the wire permutation.
  controls : C → Prop
  visible : D → Prop

namespace Chart

def read (g : Chart C D) : Sample C D → Bits D
  | .inl x => g.data x
  | .inr i => g.sat i

def same (g : Chart C D) (x y : Sample C D) : Prop :=
  (∀ i, g.controls i → (x = .inr i ↔ y = .inr i)) ∧
  (∀ j, g.visible j → g.read x j = g.read y j)

-- Affine data score, with arbitrary corrections at retained controls.
def generated (g : Chart C D) (f : Sample C D → Bool) : Prop :=
  ∃ d : Bits D → Bool, Aff d ∧
    (∀ u v, (∀ j, g.visible j → u j = v j) → d u = d v) ∧
    (∀ x, f (.inl x) = d (g.data x)) ∧
    (∀ i, ¬g.controls i → f (.inr i) = d (g.sat i))

theorem intrinsic (g : Chart C D) (f : Sample C D → Bool) :
    g.generated f ↔ Aff (fun x => f (.inl x)) ∧
      ∀ x y, g.same x y → f x = f y := by
  constructor
  · rintro ⟨d,ha,hd,hc,hs⟩
    constructor
    · intro x y z
      simp only [hc, g.linear]
      exact ha _ _ _
    · intro x y h
      by_cases hit : ∃ i, g.controls i ∧ x = .inr i
      · obtain ⟨i,hi,hx⟩ := hit
        exact congrArg f (hx.trans ((h.1 i hi).mp hx).symm)
      have eval : ∀ z, (¬ ∃ i, g.controls i ∧ z = .inr i) → f z = d (g.read z) := by
        intro z hz
        cases z with
        | inl z => exact hc z
        | inr i => exact hs i (fun hi => hz ⟨i,hi,rfl⟩)
      rw [eval x hit, eval y (by
        rintro ⟨i,hi,hy⟩
        exact hit ⟨i,hi,(h.1 i hi).mpr hy⟩)]
      exact hd _ _ h.2
  · rintro ⟨ha,h⟩
    refine ⟨fun u => f (.inl (g.data.symm u)), ?_, ?_, ?_, ?_⟩
    · intro x y z
      have inv : g.data.symm (tri x y z) =
          tri (g.data.symm x) (g.data.symm y) (g.data.symm z) := by
        apply g.data.injective
        simp only [g.linear, Equiv.apply_symm_apply]
      simp only [inv]
      exact ha _ _ _
    · intro u v e
      apply h
      constructor
      · intro i _
        simp
      · simpa only [read, Equiv.apply_symm_apply] using e
    · intro x
      simp
    · intro i hi
      apply h
      constructor
      · intro j hj
        have ne : i ≠ j := fun e => hi (e ▸ hj)
        simp [ne]
      · intro j _
        simp [read]

theorem same_space (g h : Chart C D)
    (e : ∀ x y, g.same x y ↔ h.same x y) :
    g.generated = h.generated := by
  funext f
  apply propext
  simp only [intrinsic,e]

end Chart

def run {X : Type} : List (X ≃ X) → (X ≃ X)
  | [] => Equiv.refl X
  | e :: w => e.trans (run w)

theorem history_descent {X : Type} (place : Sample C D → X)
    (R : X → X → Prop) (g h : Chart C D) (v w : List (X ≃ X))
    (gv : ∀ x y, g.same x y ↔ R (run v (place x)) (run v (place y)))
    (hw : ∀ x y, h.same x y ↔ R (run w (place x)) (run w (place y)))
    (label : ∀ x y, R (run v x) (run v y) ↔ R (run w x) (run w y)) :
    g.generated = h.generated :=
  g.same_space h (fun x y => (gv x y).trans ((label _ _).trans (hw x y).symm))

#print axioms Chart.intrinsic
#print axioms Chart.same_space
#print axioms history_descent
end Graviterra.HistoryStar

