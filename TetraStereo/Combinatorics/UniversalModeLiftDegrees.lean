import TetraStereo.Combinatorics.UniversalModeLiftProfile

/-! # From the measured proximity graph to five local differences -/
namespace TetraStereo.Combinatorics.Universal.Mode.Lift.Spatial

/-- Coordinates are indexed by cell and role. Summing over relative cells visits
each site once. Every site is near itself, so subtract one for its degree. -/
noncomputable def degree (p : Frame) (i a : Nat) : Nat :=
  (total 12 fun d => total 18 fun b => edge (observed p i d a b)) - 1

private def totals : Nat → Bool → List Nat
  | 0, false => [18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18]
  | 0, true => [18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18]
  | 1, false => [18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18]
  | 1, true => [18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18]
  | 2, false => [18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18]
  | 2, true => [18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18]
  | 3, false => [18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18]
  | 3, true => [18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18]
  | 4, false => [18,18,18,18,18,18,18,18,14,17,18,18,18,18,18,18,18,18]
  | 4, true => [18,18,18,18,18,18,18,18,14,17,18,18,18,18,18,18,18,18]
  | 5, false => [13,7,11,10,18,15,16,16,3,6,17,8,6,9,18,18,13,14]
  | 5, true => [13,7,10,10,18,15,16,16,3,6,17,7,6,9,18,18,14,13]
  | 6, false => [12,6,7,6,10,7,16,16,0,4,14,5,0,4,15,15,5,5]
  | 6, true => [12,6,7,6,10,7,16,16,0,5,16,5,0,5,15,15,5,5]
  | 7, false => [18,13,14,10,15,8,18,18,9,12,17,11,3,8,17,17,5,5]
  | 7, true => [18,13,13,10,15,8,18,18,9,12,17,10,3,8,17,17,5,5]
  | 8, false => [18,18,18,18,18,17,18,18,18,18,18,18,17,18,18,18,16,17]
  | 8, true => [18,18,18,18,18,17,18,18,18,18,18,18,17,18,18,18,17,16]
  | 9, false => [18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18]
  | 9, true => [18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18]
  | 10, false => [18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18]
  | 10, true => [18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18]
  | 11, false => [18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18]
  | 11, true => [18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18]
  | _, _ => []

def row (d a : Nat) (s : Bool) := (totals d s)[a]?.getD 0

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

set_option maxHeartbeats 260000

private theorem rowCheck : (List.range 12).all (fun d =>
    (List.range 18).all fun a => [false,true].all (fun s =>
    (total 18 fun b => near d a b s) == row d a s)) = true := by decide +kernel

private theorem row_eq {d a : Nat} (hd : d < 12) (ha : a < 18) (s : Bool) :
    (total 18 fun b => near d a b s) = row d a s := by
  have b := List.all_eq_true.mp (List.all_eq_true.mp rowCheck d (List.mem_range.mpr hd)) a
    (List.mem_range.mpr ha)
  exact beq_iff_eq.mp (List.all_eq_true.mp b s (by cases s <;> simp))


structure Env where
  d4 : Bool
  d5 : Bool
  d6 : Bool
  d7 : Bool
  d8 : Bool

def env (w i : Nat) : Env :=
  ⟨delta w i 4,delta w i 5,delta w i 6,delta w i 7,delta w i 8⟩

def pick (t : Env) (d : Nat) : Bool :=
  if d = 4 then t.d4 else if d = 5 then t.d5 else if d = 6 then t.d6 else
  if d = 7 then t.d7 else if d = 8 then t.d8 else false

def predicted (t : Env) (a : Nat) := (total 12 fun d => row d a (pick t d)) - 1

def top (t : Env) := t.d5 ^^ t.d7
def first (t : Env) := t.d6
def second (t : Env) := t.d5 ^^ t.d8
def thirdTag (t : Env) := t.d5 && t.d7

def lowRole (x y z : Bool) (b : Nat) : Bool :=
  if b = 9 ∨ b = 13 then x else if b = 16 ∨ b = 17 then y else if b = 11 then z else false

def low (t : Env) := lowRole (first t) (second t) (thirdTag t)

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

private theorem otherRows : (List.range 12).all (fun d =>
    (List.range 18).all fun a => d == 0 || (4 ≤ d && d ≤ 8) || row d a true == row d a false)
    = true := by decide +kernel

attribute [local irreducible] total row degree predicted near
set_option maxHeartbeats 280000

theorem degree_eq {w i a : Nat} {p : Frame} (hp : FitsFrame w p)
    (hi : i < 12) (ha : a < 18) : degree p i a = predicted (env w i) a := by
  unfold degree predicted
  apply congrArg (fun n : Nat => n - 1)
  apply total_congr
  intro d hd
  have eq : (total 18 fun b => edge (observed p i d a b)) = row d a (delta w i d) :=
    Eq.trans (total_congr fun _ hb => edge_spec hp hi hd ha hb) (row_eq hd ha _)
  rw [eq]
  have g := List.all_eq_true.mp (List.all_eq_true.mp otherRows d (List.mem_range.mpr hd)) a
    (List.mem_range.mpr ha)
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at g
  rcases g with (g|g)|g
  · subst d
    simp [delta,Nat.mod_eq_of_lt hi,pick]
  · have : d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by omega
    rcases this with h|h|h|h|h <;> subst d <;> rfl
  · cases delta w i d <;> cases pick (env w i) d <;> first | rfl | exact g | exact g.symm

private def classify (t : Env) : Bool :=
  (List.range 18).all fun a =>
    ((predicted t a == 192) == (a == 2 && top t)) &&
    ((predicted t a == 183) == low t a)

private theorem classify_all (t : Env) : classify t = true := by
  have h : [false,true].all (fun a => [false,true].all (fun b =>
      [false,true].all (fun c => [false,true].all (fun d => [false,true].all (fun e =>
        classify ⟨a,b,c,d,e⟩))))) = true := by decide +kernel
  have mem (v : Bool) : v ∈ [false,true] := by cases v <;> simp
  obtain ⟨a,b,c,d,e⟩ := t
  exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp h a (mem a)) b (mem b)) c (mem c)) d (mem d)) e (mem e)

theorem high_eq {w i a : Nat} {p : Frame} (hp : FitsFrame w p)
    (hi : i < 12) (ha : a < 18) :
    (degree p i a == 192) = (a == 2 && top (env w i)) := by
  rw [degree_eq hp hi ha]
  have h := List.all_eq_true.mp (classify_all (env w i)) a (List.mem_range.mpr ha)
  exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1

theorem low_eq {w i a : Nat} {p : Frame} (hp : FitsFrame w p)
    (hi : i < 12) (ha : a < 18) :
    (degree p i a == 183) = low (env w i) a := by
  rw [degree_eq hp hi ha]
  have h := List.all_eq_true.mp (classify_all (env w i)) a (List.mem_range.mpr ha)
  exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2

assert_kernel_only degree_eq
assert_kernel_only high_eq
assert_kernel_only low_eq

end TetraStereo.Combinatorics.Universal.Mode.Lift.Spatial
