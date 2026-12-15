import TetraStereo.Combinatorics.HexagonRuntimeMeter
import TetraStereo.Combinatorics.HexagonFrameFindLinks

/-!
# Walk enumeration with output and cost bounds

The graph is a constant-time adjacency table. The predicate on a
candidate link inspects two fixed six-site records. Bounds are composed
from the actual nested neighbour walks, including copies in flatMap.
-/

namespace TetraStereo.Combinatorics.HexagonCage.Runtime

variable {A B I : Type}

/-- A pair of natural-number bounds for an intermediate list. -/
structure Budget where
  size : ℕ
  work : ℕ

def start (n : ℕ) : Budget := ⟨n,1⟩

def Budget.scan (s : Budget) : Budget := ⟨s.size,s.work + loop s.size 1 + 1⟩

def Budget.branch (s t : Budget) : Budget :=
  ⟨s.size * t.size,s.work + loop s.size (t.work + t.size) + 1⟩

def Budget.plus (s t : Budget) : Budget :=
  ⟨s.size + t.size,s.work + t.work + s.size + 1⟩

structure Fits (x : Meter (List A)) (s : Budget) : Prop where
  size : x.out.length ≤ s.size
  work : x.steps ≤ s.work

def liftMap (x : Meter (List A)) (f : A → B) :=
  x.next (fun xs => emit xs (fun a => unitOp (f a)))

def liftFilter (x : Meter (List A)) (f : A → Bool) :=
  x.next (fun xs => select xs (fun a => unitOp (f a)))

def liftFlat (x : Meter (List A)) (f : A → Meter (List B)) :=
  x.next (fun xs => concatMap xs f)

variable {x y : Meter (List A)} {s t : Budget}

theorem fits_input (xs : List A) : Fits (unitOp xs) (start xs.length) := ⟨le_rfl,le_rfl⟩

theorem Fits.map (h : Fits x s) (f : A → B) : Fits (liftMap x f) s.scan := by
  constructor
  · simpa [liftMap,Meter.next,emit] using h.size
  · exact Nat.add_le_add_right (Nat.add_le_add h.work
      (cells_le h.size (fun _ _ => le_rfl))) _

theorem Fits.filter (h : Fits x s) (f : A → Bool) : Fits (liftFilter x f) s.scan := by
  constructor
  · exact (List.length_filter_le _ _).trans h.size
  · exact Nat.add_le_add_right (Nat.add_le_add h.work
      (cells_le h.size (fun _ _ => le_rfl))) _

theorem Fits.flat (h : Fits x s) {f : A → Meter (List B)} (g : ∀ a, Fits (f a) t) :
    Fits (liftFlat x f) (s.branch t) := by
  constructor
  · exact concat_length (f := fun a => (f a).out) h.size (fun a => (g a).size)
  · exact Nat.add_le_add_right (Nat.add_le_add h.work
      (cells_le h.size (fun a _ => Nat.add_le_add (g a).work (g a).size))) _

theorem Fits.append (h : Fits x s) (g : Fits y t) :
    Fits (Runtime.append x y) (s.plus t) := by
  constructor
  · simpa only [Runtime.append,List.length_append] using Nat.add_le_add h.size g.size
  · exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h.work g.work) h.size) _

variable (G : I → I → Prop) [DecidableRel G] (atoms : List I)

def adjM (x : I) := liftFilter (unitOp atoms) (fun j => decide (G x j))

def sixM :=
  liftFlat (unitOp atoms) fun x =>
    liftFlat (adjM G atoms x) fun a =>
    liftFlat (adjM G atoms a) fun u =>
    liftFlat (adjM G atoms u) fun c =>
    liftFlat (adjM G atoms c) fun z =>
    liftMap (adjM G atoms z) fun b => Ring.mk x a u c z b

def fromM (r : Ring I) :=
  append
    (liftFlat (adjM G atoms r.a) fun w =>
      liftFlat (adjM G atoms w) fun d =>
      liftMap (adjM G atoms d) fun y => Link.two r w d y)
    (liftFlat (adjM G atoms r.c) fun y =>
      liftMap (adjM G atoms y) fun w => Link.three r w y)

variable [DecidableEq I]

def poolM :=
  let roots := liftFilter (sixM G atoms) (fun r => decide (Cycle G r))
  liftFilter (liftFlat roots (fromM G atoms)) (fun l => decide (Legal G l))

/-- Fixed-depth composition of sums and products in the label-list length. -/
def walkBudget (n : ℕ) : Budget :=
  let a := (start n).scan
  let roots := ((start n).branch (a.branch (a.branch (a.branch (a.branch a.scan))))).scan
  let leaves := (a.branch (a.branch a.scan)).plus (a.branch a.scan)
  (roots.branch leaves).scan

theorem poolM_out : (poolM G atoms).out = legalLinks G atoms := rfl

theorem poolM_fits : Fits (poolM G atoms) (walkBudget atoms.length) := by
  have ha (i : I) : Fits (adjM G atoms i) (start atoms.length).scan :=
    (fits_input _).filter _
  unfold poolM walkBudget sixM fromM
  apply Fits.filter
  apply Fits.flat
  · apply Fits.filter
    apply (fits_input _).flat
    intro x
    apply (ha x).flat
    intro a
    apply (ha a).flat
    intro u
    apply (ha u).flat
    intro c
    apply (ha c).flat
    intro z
    exact (ha z).map _
  · intro r
    apply Fits.append
    · apply (ha _).flat
      intro w
      apply (ha _).flat
      intro d
      exact (ha d).map _
    · apply (ha _).flat
      intro y
      exact (ha y).map _

theorem walk_size (n : ℕ) : (walkBudget n).size = n^9 + n^8 := by
  simp only [walkBudget,Budget.scan,Budget.branch,Budget.plus,start]
  ring

assert_kernel_only poolM_out
assert_kernel_only poolM_fits
assert_kernel_only walk_size

end TetraStereo.Combinatorics.HexagonCage.Runtime
