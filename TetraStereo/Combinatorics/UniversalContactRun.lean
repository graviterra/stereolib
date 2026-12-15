import TetraStereo.Combinatorics.UniversalContactFixed

/-!
# Testing a motion from sign codes and contacts

One sweep from the original fan determines whether a reversal is
required and possible with no contacts. A second peak scan supplies
the common squared diameter for a single pass over all contacts.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan.Data

open HexagonStrip HexagonCage.Runtime
variable {J E : Type} (D : Data J E) (a b : J → ℚ)

def bits (a : J → ℚ) (x : J) := decide (0 < a x)

def checkM : Meter Bool :=
  (peakM D.k D.xs).next fun u =>
    forAll D.es fun e =>
      let eq := (unitOp (bits a (D.i e))).both (unitOp (bits a (D.j e))) (· == ·)
      eq.next (D.edgeM u e)

def signM : Meter Bool :=
  (runM D.xs D.l D.L D.k a b).next fun z =>
    ((unitOp (!z.1)).or (D.checkM a)).localOp (z.2 && ·)

theorem checkM_steps : (D.checkM a).steps = 3*D.xs.length + 36*D.es.length + 3 := by
  simp only [checkM,forAll,Meter.next,Meter.both,unitOp,peakM_steps,
    edgeM,gateM_steps,cells_const,loop]
  ring

theorem signM_steps : (D.signM a b).steps = 15*D.xs.length + 36*D.es.length + 21 := by
  simp only [signM,Meter.next,Meter.localOp,Meter.or,Meter.both,unitOp,
    runM_steps,checkM_steps]
  omega

variable {D a b} {p q : (Fin 3 ⊕ J) → V}

theorem checkM_iff (h : D.Listed) (v : D.Valid) :
    (D.checkM a).out = true ↔ D.accepts (bits a) D.top := by
  let s := 4-D.peakQ
  have e : (s:ℝ) = D.top := by unfold s top M; push_cast; rfl
  rw [← e,← flags_iff h v e.le]
  have eq : 4-s = D.peakQ := sub_sub_cancel _ _
  simp only [checkM,forAll,Meter.next,Meter.both,unitOp,List.all_eq_true,flags,eq,peakQ]

theorem reversal_iff (h : D.Listed)
    (ha : ∀ j, Signed (a j) (orient (p ∘ cell j)))
    (hb : ∀ j, Signed (b j) (orient (q ∘ cell j))) :
    (runM D.xs D.l D.L D.k a b).out.1 = true ↔ ¬ Compatible p q := by
  rw [runM_reverses]
  unfold Compatible
  push Not
  refine exists_congr fun j => ?_
  rw [and_iff_right (h.2 j),mul_neg_iff,mul_neg_iff,(ha j).1,(ha j).2,(hb j).1,(hb j).2]

private theorem combine (z : Bool × Bool) (check : Bool) :
    (z.2 && (!z.1 || check)) = true ↔ z.2 = true ∧ (z.1 = true → check = true) := by
  cases z with
  | mk x y => cases x <;> cases y <;> cases check <;> decide

theorem signM_iff (h : D.Listed) (v : D.Valid)
    (hp : p ∈ D.region) (hq : q ∈ D.region)
    (ha : ∀ j, Signed (a j) (orient (p ∘ cell j)))
    (hb : ∀ j, Signed (b j) (orient (q ∘ cell j))) :
    (D.signM a b).out = true ↔ JoinedIn D.region p q := by
  letI := h.finite
  letI := h.inhabited
  have start := runM_signs (xs := D.xs) (l := D.l) (L := D.L) (k := D.k)
    h.1 h.2 v.1 v.2 hp.1 hq.1 ha hb
  let z := (runM D.xs D.l D.L D.k a b).out
  change (z.2 && (!z.1 || (D.checkM a).out)) = true ↔ _
  rw [combine]
  unfold z
  rw [start,reversal_iff h ha hb,checkM_iff h v]
  exact (motion_bands (v.peak h) v.pos v.hK hp hq (code_marks ha)).symm

assert_kernel_only checkM_steps
assert_kernel_only signM_steps
assert_kernel_only checkM_iff
assert_kernel_only signM_iff
end TetraStereo.Combinatorics.Universal.Flip.Fan.Data
