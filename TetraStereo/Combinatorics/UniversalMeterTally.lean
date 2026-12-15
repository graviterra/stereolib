import TetraStereo.Combinatorics.UniversalMeterQuery

/-!
# Meter a joint sign pattern

A unit surcharge at each root-query invocation measures the exact
multiplicity of those invocations, independently of their own costs.
-/
namespace TetraStereo.Combinatorics.Universal.Work
open HexagonCage.Runtime
variable {α : Type}

abbrev QMeter (α : Type) := UP α → Meter (Branch α ℤ)

def tallyM (q : QMeter α) (g : UP α) : Conditions α → Meter (Branch α ℤ)
  | [] => (q g).localOp id
  | (p,k)::ps =>
    (timesM g p).next fun w => (timesM w p).next fun u =>
      if k = 0 then
        (tallyM q g ps).next fun a => (tallyM q u ps).next fun b =>
          combineM (fun x y => 2*x - 2*y) a b
      else if k = 1 ∨ k = -1 then
        (tallyM q u ps).next fun a => (tallyM q w ps).next fun b =>
          combineM (fun x y => x+k*y) a b
      else unitOp (.leaf 0)

theorem tallyM_out (q : QMeter α) (g : UP α) (ps : Conditions α) :
    (tallyM q g ps).out = tally (fun t => (q t).out) g ps := by
  induction ps generalizing g with
  | nil => rfl
  | cons a ps ih =>
    obtain ⟨p,k⟩ := a
    simp only [tallyM,tally,Meter.next,timesM_out]
    split_ifs <;> simp [ih,unitOp]

def surcharge (q : QMeter α) : QMeter α := fun p => (q p).localOp id

@[simp] theorem surcharge_out (q : QMeter α) (g : UP α) (ps : Conditions α) :
    (tallyM (surcharge q) g ps).out = (tallyM q g ps).out := by
  rw [tallyM_out,tallyM_out]; rfl

theorem exact_calls (q : QMeter α) (g : UP α) (ps : Conditions α)
    (valid : ∀ t ∈ ps, t.2 = 0 ∨ t.2 = 1 ∨ t.2 = -1) :
    (tallyM (surcharge q) g ps).steps = (tallyM q g ps).steps + 2^ps.length := by
  induction ps generalizing g with
  | nil => simp [tallyM,surcharge,Meter.localOp]
  | cons a ps ih =>
    obtain ⟨p,k⟩ := a
    have hv : k = 0 ∨ k = 1 ∨ k = -1 := valid (p,k) (by simp)
    have h (u : UP α) := ih u (fun t ht => valid t (List.mem_cons_of_mem _ ht))
    rcases hv with rfl|rfl|rfl <;>
      simp [tallyM,Meter.next,h,pow_succ] <;> omega

def rootM (f : UP α) (ps : Conditions α) :=
  (tallyM (queryM f) [1] ps).next fun t =>
    chooseM (fun k => unitOp (if 0 < k then .top else .bot)) t

@[simp] theorem rootM_out (f : UP α) (ps : Conditions α) :
    (rootM f ps).out = rootMatch (rootQuery f) ps := by
  simp [rootM,Meter.next,tallyM_out,unitOp,rootMatch]

/-- One fold cell per summand, in addition to the body on that cell. -/
def foldM {ι : Type} (base : Formula α) (op : Formula α → Formula α → Formula α)
    (f : ι → Meter (Formula α)) : List ι → Meter (Formula α)
  | [] => unitOp base
  | i::is => (f i).both (foldM base op f is) op

theorem foldM_out {ι : Type} (base : Formula α) (op : Formula α → Formula α → Formula α)
    (f : ι → Meter (Formula α)) (xs : List ι) :
    (foldM base op f xs).out = xs.foldr (fun i t => op (f i).out t) base := by
  induction xs <;> simp_all [foldM,Meter.both,unitOp]

theorem foldM_steps {ι : Type} (base : Formula α) (op : Formula α → Formula α → Formula α)
    (f : ι → Meter (Formula α)) (xs : List ι) :
    (foldM base op f xs).steps = cells xs (fun i => (f i).steps) := by
  induction xs with
  | nil => rfl
  | cons i xs h =>
    simp only [foldM,Meter.both,h,cells,List.map_cons,List.sum_cons]
    omega

def endMatchM (ps : Conditions α) (b : Bool) : Meter (Formula α) :=
  foldM .top Formula.and (fun t =>
    (endM t.1 b).next fun u =>
      chooseM (fun s => unitOp (if s = t.2 then .top else .bot)) u) ps

@[simp] theorem endMatchM_out (ps : Conditions α) (b : Bool) :
    (endMatchM ps b).out = endMatch ps b := by
  simp [endMatchM,endMatch,foldM_out,Formula.all,Meter.next,unitOp]

def witnessM (ps : Conditions α) : Meter (Formula α) :=
  (endMatchM ps false).both ((endMatchM ps true).both
    ((supportM ps).next fun u => chooseM (fun f =>
      (rootM f ps).both ((derivM f).next fun d => rootM d ps) Formula.or) u)
      Formula.or) Formula.or

@[simp] theorem witnessM_out (ps : Conditions α) : (witnessM ps).out = witness ps := by
  simp [witnessM,witness,Meter.both,Meter.next,derivM_out]

assert_kernel_only exact_calls
assert_kernel_only foldM_steps
assert_kernel_only witnessM_out
end TetraStereo.Combinatorics.Universal.Work
