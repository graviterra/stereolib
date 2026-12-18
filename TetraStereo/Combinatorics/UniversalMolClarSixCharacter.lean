import TetraStereo.Combinatorics.UniversalMolClarLoopMarginals

/-! # Characters of spectator lists

Connected-component labels can occur more than once. Erasing equal
pairs preserves every Boolean sign product and leaves just the
labels occurring with odd multiplicity. The reduction is executable.
-/
namespace TetraStereo.Clar.Six
open Finset
open scoped Classical
noncomputable section
variable {J : Type*}

def polarity (b : Bool) : ℂ := if b then -1 else 1

theorem polarity_not (b : Bool) : polarity (!b) = -polarity b := by
  cases b <;> simp [polarity]

theorem polarity_sq (b : Bool) : polarity b * polarity b = 1 := by
  cases b <;> simp [polarity]

def character (T : List J) (z : J → Bool) := (T.map (fun i => polarity (z i))).prod

@[simp] theorem char_nil (z : J → Bool) : character [] z = 1 := rfl

@[simp] theorem char_cons (i : J) (T : List J) (z : J → Bool) :
    character (i::T) z = polarity (z i) * character T z := rfl

theorem char_congr {T : List J} {x y : J → Bool} (k : ∀ i ∈ T, x i = y i) :
    character T x = character T y := by
  exact congrArg List.prod (List.map_congr_left (fun i h => congrArg polarity (k i h)))

theorem char_map {K : Type*} (T : List J) (p : J → K) (z : K → Bool) :
    character (T.map p) z = character T (z ∘ p) := by simp [character,List.map_map,Function.comp_def]

variable [DecidableEq J]

def oddLabels : List J → List J
  | [] => []
  | i::T =>
    let s := oddLabels T
    if i ∈ s then s.erase i else i::s

theorem odd_nodup (T : List J) : (oddLabels T).Nodup := by
  induction T with
  | nil => simp [oddLabels]
  | cons i T ih =>
    rw [oddLabels]
    split
    · exact ih.erase _
    exact List.nodup_cons.mpr ⟨by assumption,ih⟩

theorem odd_mem {i : J} {T : List J} (m : i ∈ oddLabels T) : i ∈ T := by
  induction T with
  | nil => exact m
  | cons j T ih =>
    simp only [oddLabels] at m
    split at m
    · exact List.mem_cons_of_mem _ (ih (List.mem_of_mem_erase m))
    exact List.mem_cons.mpr ((List.mem_cons.mp m).imp_right ih)

theorem char_odd (T : List J) (z : J → Bool) :
    character (oddLabels T) z = character T z := by
  induction T with
  | nil => rfl
  | cons i T ih =>
    rw [char_cons,←ih,oddLabels]
    split
    next h =>
      have k : polarity (z i) * character ((oddLabels T).erase i) z =
          character (oddLabels T) z := List.prod_map_erase (fun j => polarity (z j)) h
      rw [←k,←mul_assoc,polarity_sq,one_mul]
    rfl

assert_kernel_only char_odd
end
end TetraStereo.Clar.Six
