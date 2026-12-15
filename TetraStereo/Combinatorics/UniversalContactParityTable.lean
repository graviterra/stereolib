import TetraStereo.Combinatorics.HexagonRuntimeMeter

/-!
# A finite table of parity constraints

Each vertex names a representative and carries a bit relative to it.
An arbitrary assignment of representative bits gives an assignment of
all vertices. Equating two representatives up to a specified bit
requires one materialized table update, with no chains of deferred
function evaluations.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan.Parity

open HexagonCage.Runtime

variable {J : Type}

abbrev Rows (J : Type) := List (J × J × Bool)

def Covers (t : Rows J) := ∀ i, i ∈ t.map Prod.fst

def start (xs : List J) : Meter (Rows J) := emit xs fun i => unitOp (i,i,false)

theorem start_steps (xs : List J) : (start xs).steps = 2*xs.length+1 := by
  simp only [start,emit,unitOp,cells_const,loop]
  omega

theorem start_length (xs : List J) : (start xs).out.length = xs.length := by simp [start,emit]

theorem start_covers {xs : List J} (full : ∀ i, i ∈ xs) : Covers (start xs).out := by
  simpa [Covers,start,emit,unitOp,List.map_map,Function.comp_def] using full

variable [DecidableEq J]

/-- Scan the whole association list. The fallback is harmless since
only covered tables are used in the semantics. -/
def readM (i : J) : Rows J → Meter (J × Bool)
  | [] => unitOp (i,false)
  | r::rs => (readM i rs).next fun z =>
    (unitOp (decide (i = r.1))).localOp fun hit => if hit then r.2 else z

def editM (u v : J) (f : Bool) (t : Rows J) : Meter (Rows J) :=
  emit t fun r =>
    (unitOp (decide (r.2.1 = u))).both (unitOp (r.2.2 ^^ f)) fun hit y =>
      if hit then (r.1,v,y) else r

theorem readM_steps (i : J) (t : Rows J) : (readM i t).steps = 3*t.length+1 := by
  induction t with
  | nil => rfl
  | cons r rs ih =>
    simp only [readM,Meter.next,Meter.localOp,unitOp,ih,List.length_cons]
    omega

theorem editM_steps (u v : J) (f : Bool) (t : Rows J) :
    (editM u v f t).steps = 4*t.length+1 := by
  simp only [editM,emit,Meter.both,unitOp,cells_const,loop]
  omega

theorem editM_length (u v : J) (f : Bool) (t : Rows J) :
    (editM u v f t).out.length = t.length := by simp [editM,emit]

theorem editM_covers (u v : J) (f : Bool) {t : Rows J} (cov : Covers t) :
    Covers (editM u v f t).out := by
  simp only [Covers,editM,emit,Meter.both,unitOp,List.map_map,Function.comp_def]
  simpa [Covers,apply_ite Prod.fst] using cov

def value (g : J → Bool) (r : J × Bool) : Bool := g r.1 ^^ r.2

def paint (t : Rows J) (g : J → Bool) (i : J) : Bool := value g (readM i t).out

theorem start_paint (xs : List J) (g : J → Bool) : paint (start xs).out g = g := by
  funext i
  induction xs with
  | nil => simp [paint,value,start,emit,readM,unitOp]
  | cons x xs ih =>
    simp only [paint,value,start,emit,List.map_cons,readM,unitOp,Meter.localOp,Meter.next]
      at ih ⊢
    by_cases h : i = x
    · simp [h]
    simpa [h] using ih

def redirect (u v : J) (f : Bool) (g : J → Bool) (i : J) :=
  if i = u then g v ^^ f else g i

private theorem read_edit (u v : J) (f : Bool) (g : J → Bool) (i : J) (t : Rows J)
    (mem : i ∈ t.map Prod.fst) :
    paint (editM u v f t).out g i = paint t (redirect u v f g) i := by
  induction t with
  | nil => simp at mem
  | cons r rs ih =>
    simp only [List.map_cons,List.mem_cons] at mem
    by_cases h : i = r.1
    · simp only [paint,value,readM,editM,emit,unitOp,Meter.both,List.map_cons,Meter.next,
        Meter.localOp,redirect]
      by_cases hit : r.2.1 = u
      · simp [hit,h]
        cases r.2.2 <;> cases f <;> rfl
      simp [hit,h]
    specialize ih (mem.resolve_left h)
    simp only [paint,readM,editM,emit,unitOp,Meter.both,List.map_cons,Meter.next,
      Meter.localOp] at ih ⊢
    by_cases hit : r.2.1 = u <;> simpa only [hit,h,decide_true,decide_false,ite_false,
      ite_true,Bool.false_eq_true] using ih

theorem edit_paint (u v : J) (f : Bool) (g : J → Bool) {t : Rows J} (cov : Covers t) :
    paint (editM u v f t).out g = paint t (redirect u v f g) :=
  funext fun i => read_edit u v f g i t (cov i)

assert_kernel_only edit_paint
assert_kernel_only start_paint

end TetraStereo.Combinatorics.Universal.Flip.Fan.Parity
