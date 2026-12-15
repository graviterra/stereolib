import TetraStereo.Combinatorics.UniversalGaugeTransport
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# Eleven fixed queries distinguish the lift word up to complementation

Assume the radius-eight squared-distance mask multiplicity follows the
specified trace formula for nonconstant relative flips. An isolated
run of three noncut matrices exposes exactly the middle edge. One
additional isolated noncut matrix ensures an even number of cuts.
The eleven probes below are fixed independently of the unknown word.

This theorem takes the trace rule as input. It does not derive that
rule from a molecule, or assert a lower bound for other probes.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Gauge.Probe

open Transport

abbrev Index := Fin 12
abbrev Bits := Word 12

structure Mat where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def mul (x y : Mat) : Mat :=
  ⟨x.a*y.a + x.b*y.c, x.a*y.b + x.b*y.d,
   x.c*y.a + x.d*y.c, x.c*y.b + x.d*y.d⟩

def tr (x : Mat) := x.a + x.d

def product : List Mat → Mat
  | [] => ⟨1,0,0,1⟩
  | x::xs => mul x (product xs)

def cut : Mat := ⟨8,0,0,0⟩
def joint (level : Bool) : Mat := ⟨8,4,4,if level then 2 else 0⟩

def edge (w : Bits) (i : Index) : Bool := decide (w i = w (i+1))

def cell (w d : Bits) (i : Index) :=
  if d i = d (i+1) then joint (edge w i) else cut

private def indices : List Index := [0,1,2,3,4,5,6,7,8,9,10,11]

def trace12 (f : Index → Mat) := tr (product (indices.map f))

def toggle (w d : Bits) : Bits := fun i => w i ^^ d i

def TraceLaw (count : Bits → Bits → ℕ) :=
  ∀ w d, (∃ i : Index, d i ≠ d (i+1)) → count w (toggle w d) = trace12 (cell w d)

private theorem assoc (x y z : Mat) : mul (mul x y) z = mul x (mul y z) := by
  simp only [mul,Mat.mk.injEq]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

private theorem last (xs : List Mat) (x : Mat) :
    product (xs ++ [x]) = mul (product xs) x := by
  induction xs with
  | nil => simp [product,mul]
  | cons y ys ih => rw [List.cons_append,product,ih,product,assoc]

private theorem step (f : Index → Mat) : trace12 (fun i => f (i+1)) = trace12 f := by
  have order : indices.map (fun i => i+1) = indices.tail ++ [0] := by decide +kernel
  have cyclic (x y : Mat) : tr (mul x y) = tr (mul y x) := by simp only [tr,mul]; ring
  unfold trace12
  change tr (product (indices.map (f ∘ fun i => i+1))) = _
  rw [← List.map_map (f := fun i : Index => i+1) (g := f),order,List.map_append,
    List.map_singleton,last,cyclic]
  rfl

theorem rotate (f : Index → Mat) (j : Index) : trace12 (fun i => f (j+i)) = trace12 f := by
  have go (t : ℕ) : trace12 (fun i => f (Fin.ofNat 12 t+i)) = trace12 f := by
    induction t with
    | zero => simp
    | succ t ih =>
      have s : Fin.ofNat 12 t + 1 = Fin.ofNat 12 (t+1) := Fin.ofNat_add t (1 : Index)
      rw [← s]
      simpa only [add_assoc,add_comm (1 : Index)] using
        (step (fun i => f (Fin.ofNat 12 t+i))).trans ih
  simpa only [Fin.ofNat_val_eq_self] using go j.val

/-- Offsets start at the cut two places before the requested edge. -/
def pattern : Bits :=
  ![false,true,true,true,true,false,false,true,false,true,false,true]

def probe (i : Index) : Bits := fun j => pattern (j - (i-2))

theorem probe_nonconstant (i : Index) : ∃ j, probe i j ≠ probe i (j+1) := by
  refine ⟨i-2,?_⟩
  rw [probe,probe,sub_self,add_sub_cancel_left]
  decide +kernel

private theorem isolated : ∀ a b c d : Bool,
    tr (product [cut,joint a,joint b,joint c,cut,joint d,cut,cut,cut,cut,cut,cut]) =
      8^9 * (if b then 800 else 768) := by decide +kernel

private theorem selected (f : Index → Bool) :
    trace12 (fun i => if pattern i = pattern (i+1) then joint (f i) else cut) =
      8^9 * (if f 2 then 800 else 768) :=
  isolated (f 1) (f 2) (f 3) (f 5)

theorem trace_probe (w : Bits) (i : Index) :
    trace12 (cell w (probe i)) = 8^9 * (if w i = w (i+1) then 800 else 768) := by
  rw [← rotate _ (i-2)]
  have at_offset (j : Index) : cell w (probe i) (i-2+j) =
      if pattern j = pattern (j+1) then joint (edge w (i-2+j)) else cut := by
    simp only [cell,probe,add_assoc,add_sub_cancel_left]
  have eq := selected (fun j => edge w (i-2+j))
  simp only [at_offset]
  simpa only [edge,sub_add_cancel,decide_eq_true_eq] using eq

variable {count : Bits → Bits → ℕ}

theorem probe_value (law : TraceLaw count) (w : Bits) (i : Index) :
    count w (toggle w (probe i)) = 8^9 * (if w i = w (i+1) then 800 else 768) :=
  (law w _ (probe_nonconstant i)).trans (trace_probe w i)

abbrev Answers := Fin 11 → ℕ

def observe (count : Bits → Bits → ℕ) (w : Bits) : Answers :=
  fun i => count w (toggle w (probe i.castSucc))

def different (q : Answers) (i : Fin 11) := decide (q i = 8^9*768)

def integrate (q : Answers) : ℕ → Bool
  | 0 => false
  | i+1 => if h : i < 11 then integrate q i ^^ different q ⟨i,h⟩ else false

def recover (q : Answers) : Bits := fun i => integrate q i.val

theorem read_edge (law : TraceLaw count) (w : Bits) (i : Fin 11) :
    different (observe count w) i = (w i.castSucc ^^ w i.succ) := by
  have next : i.castSucc + 1 = i.succ := by revert i; decide +kernel
  rw [different,observe,probe_value law,next]
  cases w i.castSucc <;> cases w i.succ <;> decide +kernel

theorem recovered (law : TraceLaw count) (w : Bits) :
    recover (observe count w) = fun i => w i ^^ w 0 := by
  have go (t : ℕ) (ht : t < 12) :
      integrate (observe count w) t = (w ⟨t,ht⟩ ^^ w 0) := by
    induction t with
    | zero =>
      change false = (w 0 ^^ w 0)
      simp
    | succ t ih =>
      have lt : t < 11 := by omega
      rw [integrate,dif_pos lt,read_edge law,ih (by omega)]
      exact (show ∀ a b c : Bool, ((a ^^ c) ^^ (a ^^ b)) = (b ^^ c) by decide +kernel)
        (w ⟨t,by omega⟩) (w ⟨t+1,ht⟩) (w 0)
  exact funext fun i => go i.val i.isLt

theorem eleven_iff (law : TraceLaw count) (w v : Bits) :
    observe count w = observe count v ↔ w = v ∨ w = Transport.flip v := by
  constructor
  · intro same
    have eq := congrArg recover same
    rw [recovered law,recovered law] at eq
    by_cases first : w 0 = v 0
    · left
      funext i
      have cancel : ∀ a b c d : Bool, c = d → (a ^^ c) = (b ^^ d) → a = b := by
        decide +kernel
      exact cancel _ _ _ _ first (congrFun eq i)
    right
    funext i
    have cancel : ∀ a b c d : Bool, c ≠ d → (a ^^ c) = (b ^^ d) → a = !b := by
      decide +kernel
    exact cancel (w i) (v i) _ _ first (congrFun eq i)
  rintro (rfl|rfl)
  · rfl
  funext i
  simp only [observe,probe_value law,Transport.flip]
  have flipped : ∀ x y : Bool, ((!x) = (!y)) ↔ x = y := by decide +kernel
  by_cases eq : v i.castSucc = v (i.castSucc+1)
  · rw [if_pos ((flipped _ _).mpr eq),if_pos eq]
  rw [if_neg (mt (flipped _ _).mp eq),if_neg eq]

assert_kernel_only rotate
assert_kernel_only probe_nonconstant
assert_kernel_only trace_probe
assert_kernel_only probe_value
assert_kernel_only read_edge
assert_kernel_only recovered
assert_kernel_only eleven_iff
end TetraStereo.Combinatorics.UniversalStereo.Gauge.Probe
