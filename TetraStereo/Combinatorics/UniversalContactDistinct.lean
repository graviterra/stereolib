import TetraStereo.Combinatorics.UniversalContactParityTable
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting distinct visible parity representatives

Materialize one visibility bit and representative per input entry.
An active entry counts exactly when the suffix has no active entry
with the same representative. The eager charge includes all suffix
scans, even for inactive rows. It never recomputes visibility or a
table lookup inside a suffix scan.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan.Parity

open HexagonCage.Runtime

variable {J : Type} [DecidableEq J]

def reps (t : Rows J) (live : J → Meter Bool) : Set J :=
  Set.range (fun x : {x // (live x).out = true} => (readM x.val t).out.1)

private def collectM (xs : List J) (t : Rows J) (live : J → Meter Bool) :
    Meter (List (Bool × J)) :=
  emit xs fun x => (live x).both (readM x t) fun bit r => (bit,r.1)

private def suffixM (x : J) (rows : List (Bool × J)) : Meter Bool :=
  forAny rows fun r => (unitOp r.1).and (unitOp (decide (r.2 = x)))

private def countM : List (Bool × J) → Meter ℕ
  | [] => unitOp 0
  | r::rs => (countM rs).next fun n =>
    let last := (suffixM r.2 rs).localOp fun hit => !hit
    let count := (last.localOp (r.1 && ·)).localOp Bool.toNat
    count.localOp (n + ·)

def distinctM (xs : List J) (t : Rows J) (live : J → Meter Bool) : Meter ℕ :=
  (collectM xs t live).next countM

private def visible : List (Bool × J) → Finset J
  | [] => ∅
  | (false,_)::rs => visible rs
  | (true,x)::rs => insert x (visible rs)

private theorem mem_visible (x : J) (rs : List (Bool × J)) :
    x ∈ visible rs ↔ (true,x) ∈ rs := by
  induction rs with
  | nil => simp [visible]
  | cons r rs ih =>
    obtain ⟨b,y⟩ := r
    cases b <;> simp [visible,ih]

private theorem suffixM_iff (x : J) (rs : List (Bool × J)) :
    (suffixM x rs).out = true ↔ x ∈ visible rs := by
  rw [mem_visible]
  simp [suffixM,forAny,Meter.and,Meter.both,unitOp]

private theorem countM_out (rs : List (Bool × J)) : (countM rs).out = (visible rs).card := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨b,x⟩ := r
    cases b
    · simp [visible,countM,Meter.next,Meter.localOp,ih]
    by_cases h : x ∈ visible rs
    · have hit := (suffixM_iff x rs).mpr h
      simp [visible,countM,Meter.next,Meter.localOp,ih,hit,Finset.insert_eq_of_mem h]
    have miss := Bool.eq_false_iff.mpr (mt (suffixM_iff x rs).mp h)
    simp [visible,countM,Meter.next,Meter.localOp,ih,miss,Finset.card_insert_of_notMem h]

private theorem countM_steps (rs : List (Bool × J)) :
    (countM rs).steps = 2*rs.length^2 + 4*rs.length + 1 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [countM,Meter.next,Meter.localOp,ih,suffixM,forAny,Meter.and,
      Meter.both,unitOp,cells_const,loop,List.length_cons]
    ring

variable (xs : List J) (t : Rows J) (live : J → Meter Bool)

private theorem collectM_visible (full : ∀ x, x ∈ xs) :
    (visible (collectM xs t live).out : Set J) = reps t live := by
  ext x
  simp only [Finset.mem_coe,mem_visible,collectM,emit,Meter.both,List.mem_map,
    Prod.mk.injEq,full,true_and,reps,Set.mem_range]
  constructor
  · rintro ⟨y,hy,eq⟩
    exact ⟨⟨y,hy⟩,eq⟩
  rintro ⟨⟨y,hy⟩,eq⟩
  exact ⟨y,hy,eq⟩

theorem distinctM_out (full : ∀ x, x ∈ xs) :
    (distinctM xs t live).out = Nat.card (reps t live) := by
  rw [← collectM_visible xs t live full]
  exact (countM_out _).trans (Nat.card_eq_finsetCard _).symm

theorem distinctM_steps {b : ℕ} (cost : ∀ x, (live x).steps = b) :
    (distinctM xs t live).steps = 3 + xs.length * (b + 3*t.length + 2*xs.length + 7) := by
  simp only [distinctM,Meter.next,countM_steps,collectM,emit,Meter.both,
    readM_steps,cost,cells_const,loop,List.length_map]
  ring

/-- Duplicate labels, two active rows sharing one root and a final
inactive row for that same root. -/
theorem distinctM_replay :
    let xs := [0,0,1,2,3]
    let t : Rows ℕ := [(0,1,false),(1,1,true),(2,2,true),(3,1,false)]
    (distinctM xs t (fun x => unitOp (decide (x < 3)))).out = 2 ∧
    (distinctM xs t (fun _ => unitOp false)).out = 0 := by
  decide +kernel

assert_kernel_only distinctM_out
assert_kernel_only distinctM_steps
assert_kernel_only distinctM_replay

end TetraStereo.Combinatorics.Universal.Flip.Fan.Parity
