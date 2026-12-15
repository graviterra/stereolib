import TetraStereo.Combinatorics.UniversalGaugeFinite

/-! # Common realization of finite local relations of arbitrary arity

A row specifies any subset of labels in a shared coordinate system.
The returned union specifies precisely the labels used by the selected
rows. This applies to discrete stereo attributes as well as coordinates
with decidable equality. Unmeasured contacts, unlisted conformations
and independently moving coordinate systems are not inferred.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Gauge
open Relation
variable {I A W : Type}

namespace Join
open Palette
variable {n : ℕ}

abbrev Row (A W : Type) := A → Option W

def Extends (p r : Row A W) := ∀ a v, r a = some v → p a = some v
def Joint (P : Fin n → List (Row A W)) (p : Row A W) := ∀ i, ∃ r ∈ P i, Extends p r

def join (g : Fin n → Row A W) : Row A W :=
  fun a => (List.finRange n).findSome? (fun i => g i a)

def EqualOn (r t : Row A W) := ∀ a u v, r a = some u → t a = some v → u = v

theorem joins {g : Fin n → Row A W} (ok : ∀ i j, EqualOn (g i) (g j)) (i : Fin n) :
    Extends (join g) (g i) := by
  intro a v e
  unfold join
  cases t : (List.finRange n).findSome? (fun j => g j a) with
  | none =>
    have k := List.findSome?_eq_none_iff.mp t i (List.mem_finRange _)
    exact (by rw [e] at k; contradiction)
  | some w =>
    obtain ⟨j,_,eq⟩ := List.exists_of_findSome?_eq_some t
    exact congrArg some (ok j i a w v eq e)

theorem joint_iff (P : Fin n → List (Row A W)) :
    (∃ p, Joint P p) ↔ ∃ g : Fin n → Row A W, (∀ i, g i ∈ P i) ∧ ∀ i j, EqualOn (g i) (g j) := by
  constructor
  · rintro ⟨p,h⟩
    unfold Joint at h
    choose g mem hg using h
    exact ⟨g,mem,fun i j a u v l r => Option.some.inj
      ((hg i a u l).symm.trans (hg j a v r))⟩
  rintro ⟨g,mem,ok⟩
  exact ⟨join g,fun i => ⟨_,mem i,joins ok i⟩⟩

def flag : Ops Bool := ⟨false,fun a b => !a || b⟩
def bit (b : Bool) : ℝ := if b then 1 else 0

theorem flag_ok : Interprets flag bit where
  zero := rfl
  le a b := by cases a <;> cases b <;> norm_num [flag,bit]

variable [DecidableEq W]
def clash : Option W → Option W → Bool
  | some u,some v => decide (u ≠ v)
  | _,_ => false

def conflictOn (labels : List A) (r t : Row A W) :=
  labels.any (fun a => clash (r a) (t a))

def tests (n : ℕ) (labels : List A) : List (PairCost n (Row A W) Bool) :=
  (List.finRange n).flatMap fun i =>
    (List.finRange n).map fun j => ⟨i,j,conflictOn labels⟩

variable {labels : List A} {P : Fin n → List (Row A W)}

theorem conflict_iff (cover : ∀ a, a ∈ labels) (r t : Row A W) :
    bit (conflictOn labels r t) ≤ 0 ↔ EqualOn r t := by
  have zero (b : Bool) : bit b ≤ 0 ↔ b ≠ true := by cases b <;> norm_num [bit]
  rw [zero,conflictOn,Ne,List.any_eq_true]
  constructor
  · intro h a u v l k
    by_contra e
    exact h ⟨a,cover a,by simp [l,k,clash,e]⟩
  rintro ok ⟨a,_,bad⟩
  cases l : r a <;> cases k : t a <;> simp [l,k,clash] at bad
  exact bad (ok _ _ _ l k)

theorem tests_iff (cover : ∀ a, a ∈ labels) (g : Fin n → Row A W) :
    All bit (tests n labels) 0 g ↔ ∀ i j, EqualOn (g i) (g j) := by
  simp only [All,tests,List.forall_mem_flatMap,List.forall_mem_map,List.mem_finRange,true_implies,conflict_iff cover]

def realize (labels : List A) (P : Fin n → List (Row A W)) : Option (Row A W) :=
  match (optimize flag (tests n labels) P).1 with
  | some (false,g) => some (join g)
  | _ => none

theorem realize_sound (cover : ∀ a, a ∈ labels) {p : Row A W} (out : realize labels P = some p) :
    Joint P p := by
  unfold realize at out
  split at out
  · rename_i g run
    obtain ⟨mem,h,_⟩ := optimize_sound flag_ok run
    obtain rfl := Option.some.inj out
    exact fun i => ⟨_,mem i,joins ((tests_iff cover g).mp h) i⟩
  contradiction

theorem realize_iff (cover : ∀ a, a ∈ labels) :
    (realize labels P).isSome = true ↔ ∃ p, Joint P p := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp h
    exact ⟨p,realize_sound cover hp⟩
  intro h
  obtain ⟨g,m,c⟩ := (joint_iff _).mp h
  have ok := (optimize_iff (P:=P) (rs:=tests n labels) flag_ok (ε:=0)).mpr
    ⟨le_rfl,g,m,(tests_iff cover g).mpr c⟩
  obtain ⟨⟨b,f⟩,e,low⟩ := ok
  cases b
  · simp [realize,e]
  norm_num [bit] at low

theorem realize_bound (labels : List A) (P : Fin n → List (Row A W)) :
    (optimize flag (tests n labels) P).2 ≤
      ((List.finRange n).map fun i => ((P i).length+1)/2).prod *
        (8*(n*n) + 2*(2*n)^3 + 2*(2*n) + 2*n*(2*n) + 1) := by
  have size : (tests (W := W) n labels).length = n*n := by
    simp [tests,List.length_flatMap]
  simpa only [size] using optimize_bound flag (tests n labels) P

assert_kernel_only joins
assert_kernel_only joint_iff
assert_kernel_only tests_iff
assert_kernel_only realize_sound
assert_kernel_only realize_iff
assert_kernel_only realize_bound
end Join

end TetraStereo.Combinatorics.UniversalStereo.Gauge
