import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-! Binary controls indexed by all nonzero m-bit patterns.
At each centre the syndromes of the radius-one ball visit every colour once.
The derivative of any function of the syndrome recovers that function
modulo constants. -/
namespace Graviterra.HistoryRare
abbrev Colour (m : ℕ) := Fin m → Bool
def blank (m : ℕ) : Colour m := fun _ => false
abbrev Wire (m : ℕ) := {a : Colour m // a ≠ blank m}
abbrev Cube (m : ℕ) := Wire m → Bool
variable {m : ℕ}
def add (a b : Colour m) : Colour m := fun j => Bool.xor (a j) (b j)
def step (a : Colour m) (x : Cube m) : Cube m :=
  fun j => if j.val = a then !(x j) else x j

theorem twice (a : Colour m) (x : Cube m) : step a (step a x) = x := by
  funext j
  by_cases h : j.val = a <;> simp [step, h]

theorem centre (x : Cube m) : step (blank m) x = x := by
  funext j
  simp [step,j.property]

def accum (x : Cube m) (i : Fin m) : List (Wire m) → Bool
  | [] => false
  | b :: t => Bool.xor (x b && b.val i) (accum x i t)

theorem away (x : Cube m) (i : Fin m) (a : Wire m) (t : List (Wire m))
    (ha : a ∉ t) : accum (step a.val x) i t = accum x i t := by
  induction t with
  | nil => rfl
  | cons b t ih =>
    have h : b.val ≠ a.val := fun e => ha (by rw [Subtype.ext e]; simp)
    rw [accum,accum,ih (fun e => ha (List.mem_cons_of_mem b e))]
    simp [step,h]

theorem hit (x : Cube m) (i : Fin m) (a : Wire m) (t : List (Wire m))
    (nd : t.Nodup) (ha : a ∈ t) :
    accum (step a.val x) i t = Bool.xor (accum x i t) (a.val i) := by
  induction t with
  | nil => simp at ha
  | cons b t ih =>
    obtain ⟨hb,ht⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with eq|mem
    · subst b
      rw [accum,accum,away _ _ _ _ hb]
      simp only [step, if_true]
      cases x a <;> cases a.val i <;> cases accum x i t <;> rfl
    · have h : b.val ≠ a.val := fun e => hb ((Subtype.ext e).symm ▸ mem)
      rw [accum,accum,ih ht mem]
      simp only [step,if_neg h]
      cases (x b && b.val i) <;> cases a.val i <;> cases accum x i t <;> rfl

noncomputable def syn (x : Cube m) : Colour m :=
  fun i => accum x i (Finset.univ : Finset (Wire m)).toList

theorem translate (x : Cube m) (a : Colour m) :
    syn (step a x) = add (syn x) a := by
  by_cases h : a = blank m
  · subst a
    rw [centre]
    funext i
    simp [add,blank]
  · funext i
    exact hit x i ⟨a,h⟩ _ (Finset.nodup_toList _) (by simp)

theorem recover (x : Cube m) (c : Colour m) :
    syn (step (add (syn x) c) x) = c := by
  rw [translate]
  funext i
  simp only [add]
  cases syn x i <;> cases c i <;> rfl

theorem all_once (x : Cube m) (c : Colour m) :
    ∃! a : Colour m, syn (step a x) = c := by
  refine ⟨add (syn x) c, recover x c, ?_⟩
  intro a ha
  rw [translate] at ha
  rw [← ha]
  funext i
  simp only [add]
  cases syn x i <;> cases a i <;> rfl

theorem move (x : Cube m) (c d : Colour m) (h : syn x = c) :
    syn (step (add c d) x) = d := by
  rw [← h]
  exact recover x d

noncomputable def fibreEquiv (c d : Colour m) :
    {x : Cube m // syn x = c} ≃ {x : Cube m // syn x = d} where
  toFun x := ⟨step (add c d) x.val,move x.val c d x.property⟩
  invFun x := ⟨step (add c d) x.val,by
    rw [translate,x.property]
    funext i
    simp only [add]
    cases c i <;> cases d i <;> rfl⟩
  left_inv x := Subtype.ext (twice _ _)
  right_inv x := Subtype.ext (twice _ _)

-- Linear combinations of nonzero-colour indicators are exactly
-- functions vanishing at the blank colour. A zero derivative forces
-- every coefficient of such a combination to vanish.
theorem no_relation (x : Cube m) (f : Colour m → Bool) (h0 : f (blank m) = false)
    (h : ∀ a : Wire m, f (syn (step a.val x)) = f (syn x)) :
    ∀ c : Colour m, f c = false := by
  have same (c : Colour m) : f c = f (syn x) := by
    obtain ⟨a,ha,_⟩ := all_once x c
    rw [←ha]
    by_cases hb : a = blank m
    · rw [hb,centre]
    · exact h ⟨a,hb⟩
  intro c
  exact (same c).trans ((same (blank m)).symm.trans h0)

def cover (P : Cube m → Prop) (u : {x // P x} × Colour m) := step u.2 u.1.val

theorem onto (P : Cube m → Prop) (h : ∀ x, ∃ a, P (step a x)) :
    Function.Surjective (cover P) := by
  intro x
  obtain ⟨a,ha⟩ := h x
  exact ⟨(⟨step a x,ha⟩,a),twice a x⟩

theorem incidence (P : Cube m → Prop) [DecidablePred P]
    (h : ∀ x, ∃ a, P (step a x)) :
    Fintype.card (Cube m) ≤ Fintype.card {x // P x} * Fintype.card (Colour m) := by
  rw [← Fintype.card_prod]
  exact Fintype.card_le_of_surjective _ (onto P h)

theorem sharp (c : Colour m) :
    Fintype.card (Cube m) =
      Fintype.card {x : Cube m // syn x = c} * Fintype.card (Colour m) := by
  let P := fun x : Cube m => syn x = c
  have h : Function.Bijective (cover P) := by
    refine ⟨?_,onto P (fun x => (all_once x c).exists)⟩
    rintro ⟨⟨x,hx⟩,a⟩ ⟨⟨y,hy⟩,b⟩ he
    change step a x = step b y at he
    have hab : a = b := by
      apply (all_once (step a x) c).unique
      · rw [twice]; exact hx
      · rw [he,twice]; exact hy
    subst b
    have ht := congrArg (step a) he
    rw [twice,twice] at ht
    subst y
    rfl
  rw [← Fintype.card_prod]
  exact (Fintype.card_congr (Equiv.ofBijective _ h)).symm

#print axioms incidence
#print axioms sharp
#print axioms translate
#print axioms all_once
#print axioms fibreEquiv
#print axioms no_relation
end Graviterra.HistoryRare
