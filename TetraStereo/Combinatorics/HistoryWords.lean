import TetraStereo.Combinatorics.HistoryStar

/-! Words of reversible gates first, spaces last. A word may cross the
same control value many times and use unrelated affine data maps there. -/
namespace Graviterra.HistoryStar
variable {C D : Type}

/-- Inputs to a gate include the current control value. A control at input i
is the control at output perm i, possibly complemented. -/
structure Gate (C D : Type) where
  perm : C ≃ C
  flips : Bits C
  fiber : Bits C → (Bits D ≃ Bits D)
  aff : ∀ b x y z, fiber b (tri x y z) =
      tri (fiber b x) (fiber b y) (fiber b z)

def Gate.ctrl (g : Gate C D) (b : Bits C) : Bits C :=
  fun i => Bool.xor (b (g.perm.symm i)) (g.flips i)

abbrev State (C D : Type) := Bits C × Bits D
abbrev Word (C D : Type) := List (Gate C D)

def exec : Word C D → State C D → State C D
  | [], p => p
  | g :: w, p => exec w (g.ctrl p.1, g.fiber p.1 p.2)

def dataMap : Word C D → Bits C → (Bits D ≃ Bits D)
  | [], _ => Equiv.refl _
  | g :: w, b => (g.fiber b).trans (dataMap w (g.ctrl b))

def wire : Word C D → (C ≃ C)
  | [] => Equiv.refl _
  | g :: w => g.perm.trans (wire w)

theorem data_exec (w : Word C D) (b : Bits C) (y : Bits D) :
    (exec w (b,y)).2 = dataMap w b y := by
  induction w generalizing b y with
  | nil => rfl
  | cons g w ih => exact ih _ _

theorem data_aff (w : Word C D) (b : Bits C) (x y z : Bits D) :
    dataMap w b (tri x y z) =
    tri (dataMap w b x) (dataMap w b y) (dataMap w b z) := by
  induction w generalizing b x y z with
  | nil => rfl
  | cons g w ih => simp only [dataMap,Equiv.trans_apply,g.aff,ih]

theorem control_eq (w : Word C D) (x y : State C D) (i : C) :
    (exec w x).1 (wire w i) = (exec w y).1 (wire w i) ↔ x.1 i = y.1 i := by
  induction w generalizing i x y with
  | nil => exact Iff.rfl
  | cons g w ih =>
    simp only [exec,wire,Equiv.trans_apply,ih,Gate.ctrl,Equiv.symm_apply_apply]
    cases x.1 i <;> cases y.1 i <;> cases g.flips (g.perm i) <;> decide

structure Star (C D : Type) where
  b : Bits C
  sat : C → Bits D

variable [DecidableEq C]
def Star.point (t : Star C D) : Sample C D → State C D
  | .inl y => (t.b,y)
  | .inr i => (fun j => Bool.xor (t.b j) (decide (j = i)), t.sat i)

theorem Star.ctrl (t : Star C D) (u v : Sample C D) (i : C) :
    (t.point u).1 i = (t.point v).1 i ↔ (u = .inr i ↔ v = .inr i) := by
  have ident : ∀ x : Sample C D, (t.point x).1 i = t.b i ↔ x ≠ .inr i := by
    intro x
    cases x with
    | inl => simp [point]
    | inr j =>
      by_cases e : i = j
      · subst j
        simp [point]
      · simp [point,e, Ne.symm e]
  refine Iff.trans ?_ ((iff_congr (ident u) (ident v)).trans not_iff_not)
  cases (t.point u).1 i <;> cases (t.point v).1 i <;> cases t.b i <;> decide

def Star.chart (t : Star C D) (w : Word C D) (I : C → Prop) (J : D → Prop) :
    Chart C D where
  data := dataMap w t.b
  linear := data_aff w t.b
  sat := fun i => (exec w (t.point (.inr i))).2
  controls := fun i => I (wire w i)
  visible := J

def projection (w : Word C D) (I : C → Prop) (J : D → Prop) (u v : State C D) :=
  (∀ i, I i → (exec w u).1 i = (exec w v).1 i) ∧
  (∀ j, J j → (exec w u).2 j = (exec w v).2 j)

theorem Star.correct (t : Star C D) (w : Word C D) (I : C → Prop) (J : D → Prop)
    (x y : Sample C D) :
    (t.chart w I J).same x y ↔ projection w I J (t.point x) (t.point y) := by
  have read : ∀ z, (t.chart w I J).read z = (exec w (t.point z)).2 := by
    intro z
    cases z with
    | inl a => exact (data_exec w t.b a).symm
    | inr => rfl
  unfold Chart.same projection
  rw [read,read]
  apply and_congr_left
  intro _
  constructor
  · intro h i hi
    obtain ⟨j,rfl⟩ := (wire w).surjective i
    exact (control_eq w _ _ j).mpr ((t.ctrl x y j).mpr (h j hi))
  · intro h i hi
    exact (t.ctrl x y i).mp ((control_eq w _ _ i).mp (h _ hi))

theorem word_space (v w : Word C D) (I K : C → Prop) (J L : D → Prop)
    (same : ∀ x y, projection v I J x y ↔ projection w K L x y) (t : Star C D) :
    (t.chart v I J).generated = (t.chart w K L).generated :=
  Chart.same_space _ _ (fun x y => (t.correct v I J x y).trans
    ((same _ _).trans (t.correct w K L x y).symm))

#print axioms data_aff
#print axioms control_eq
#print axioms Star.correct
#print axioms word_space
end Graviterra.HistoryStar

