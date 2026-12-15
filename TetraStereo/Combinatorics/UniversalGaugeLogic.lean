import TetraStereo.Combinatorics.UniversalPlaneData
import Mathlib.Order.Extension.Linear

/-!
# Implication graphs with a complement operation

A dual graph includes the contrapositive of every edge. A satisfying
assignment exists precisely when no literal and its complement reach
one another. This equivalence holds for arbitrary label types. For
existence one can compare reachable sets in any linear extension of
inclusion. The finite decoder below uses the first differing column of
two Boolean reachability rows, with false preceding true.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Gauge

open Relation

abbrev Lit (I : Type) := I × Bool

variable {I : Type}

def opp (u : Lit I) : Lit I := (u.1,!u.2)

def Chosen (x : I → Bool) (u : Lit I) := x u.1 = u.2

def Models (E : Lit I → Lit I → Prop) (x : I → Bool) :=
  ∀ u v, E u v → Chosen x u → Chosen x v

def Dual (E : Lit I → Lit I → Prop) := ∀ u v, E u v → E (opp v) (opp u)

def Clear (E : Lit I → Lit I → Prop) :=
  ∀ u, ¬ (ReflTransGen E u (opp u) ∧ ReflTransGen E (opp u) u)

def Exact (E : Lit I → Lit I → Prop) (R : Lit I → Lit I → Bool) :=
  ∀ u v, R u v = true ↔ ReflTransGen E u v

variable {E : Lit I → Lit I → Prop} {x : I → Bool} {u v : Lit I}
  {R : Lit I → Lit I → Bool} {ls : List (Lit I)}

@[simp] theorem opp_opp (u : Lit I) : opp (opp u) = u := by simp [opp]

@[simp] theorem chosen_opp (x : I → Bool) (u : Lit I) :
    Chosen x (opp u) ↔ ¬ Chosen x u := by
  unfold Chosen opp
  cases x u.1 <;> cases u.2 <;> simp

theorem Dual.reach (dual : Dual E) : Dual (ReflTransGen E) := by
  intro u v path
  induction path with
  | refl => exact .refl
  | tail _ edge ih => exact .head (dual _ _ edge) ih

theorem Models.reach (h : Models E x) : Models (ReflTransGen E) x := by
  intro u v path sel
  induction path with
  | refl => exact sel
  | tail _ edge ih => exact h _ _ edge ih

theorem Models.clear (h : Models E x) : Clear E := by
  rintro u ⟨forward,back⟩
  by_cases sel : Chosen x u
  · exact (chosen_opp x u).mp (h.reach _ _ forward sel) sel
  exact sel (h.reach _ _ back ((chosen_opp x u).mpr sel))

private theorem selection (P : Lit I → Prop) (act : ∀ i, x i = true ↔ P (i,true))
    (flip : ∀ u, P (opp u) ↔ ¬ P u) (u : Lit I) : Chosen x u ↔ P u := by
  rcases u with ⟨i,_|_⟩
  · change Chosen x (opp (i,true)) ↔ P (opp (i,true))
    rw [chosen_opp,flip]
    exact not_congr (act i)
  exact act i

private theorem prefer (P : Lit I → Prop) (act : ∀ i, x i = true ↔ P (i,true))
    (flip : ∀ u, P (opp u) ↔ ¬ P u)
    (stable : ∀ u v, E u v → P u → P v) : Models E x :=
  fun u v edge sel => (selection P act flip v).mpr
    (stable u v edge ((selection P act flip u).mp sel))

/-- No finite enumeration assumption is needed for abstract existence. -/
theorem models_iff (dual : Dual E) : (∃ x, Models E x) ↔ Clear E := by
  refine ⟨fun ⟨_,h⟩ => h.clear,?_⟩
  intro clean
  let row (u : Lit I) : Set (Lit I) := {v | ReflTransGen E u v}
  let rank (u : Lit I) := toLinearExtension (row u)
  have distinct (u : Lit I) : rank u ≠ rank (opp u) := by
    intro eq
    change row u = row (opp u) at eq
    apply clean u
    exact ⟨(Set.ext_iff.mp eq (opp u)).mpr ReflTransGen.refl,
      (Set.ext_iff.mp eq u).mp ReflTransGen.refl⟩
  have down (u v : Lit I) (edge : E u v) : rank v ≤ rank u :=
    toLinearExtension.monotone (show row v ⊆ row u from fun _ h => .head edge h)
  let P (u : Lit I) := rank u < rank (opp u)
  refine ⟨fun i => decide (rank (i,true) < rank (opp (i,true))),prefer P
    (fun _ => decide_eq_true_iff) ?_ ?_⟩
  · intro u
    unfold P
    rw [opp_opp,not_lt]
    exact ⟨le_of_lt,fun h => lt_of_le_of_ne h (Ne.symm (distinct u))⟩
  intro u v edge sel
  exact lt_of_le_of_lt (down u v edge)
    (lt_of_lt_of_le sel (down _ _ (dual _ _ edge)))

/-- Result and number of calls to the row accessors. Stop on the first
difference. A tie returns false. -/
def rowMeter {J : Type} (a b : J → Bool) : List J → Bool × ℕ
  | [] => (false,0)
  | j::js =>
    let c := a j
    let d := b j
    if c = d then
      let tail := rowMeter a b js
      (tail.1,2+tail.2)
    else (d,2)

def decodeMeter (R : Lit I → Lit I → Bool) (ls : List (Lit I)) (i : I) : Bool × ℕ :=
  rowMeter (R (i,true)) (R (i,false)) ls

def decode (R : Lit I → Lit I → Bool) (ls : List (Lit I)) (i : I) : Bool :=
  (decodeMeter R ls i).1

theorem decodeMeter_fst (R : Lit I → Lit I → Bool) (ls : List (Lit I)) (i : I) :
    (decodeMeter R ls i).1 = decode R ls i := rfl

theorem decodeMeter_bound (R : Lit I → Lit I → Bool) (ls : List (Lit I)) (i : I) :
    (decodeMeter R ls i).2 ≤ 2 * ls.length := by
  unfold decodeMeter
  induction ls with
  | nil => exact le_rfl
  | cons j js ih =>
    rw [rowMeter,List.length_cons]
    split <;> simp only <;> omega

assert_kernel_only Dual.reach
assert_kernel_only Models.reach
assert_kernel_only Models.clear
assert_kernel_only models_iff
assert_kernel_only decodeMeter_fst
assert_kernel_only decodeMeter_bound
end TetraStereo.Combinatorics.UniversalStereo.Gauge
