import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Function.Iterate
import TetraStereo.KernelOnly

/-! # A two-dimensional radix with variable digit directions

The first coordinate of each direction is one. Its second coordinate
can be any integer, including either choice of a binary switch. Division
recovers each digit by parity and then the entire next integer vector.
The expansion is finite and includes a free integer remainder.
-/

namespace TetraStereo.Combinatorics.ContactRadix

abbrev Plane := ℤ × ℤ

def M : Plane →+ Plane where
  toFun p := (-2 * p.2, p.1 + p.2)
  map_zero' := by simp
  map_add' x y := by
    apply Prod.ext <;> simp <;> omega

/-- Multiplication of the digit vector (1,b) by the integer d. -/
def term (b d : ℤ) : Plane := (d,b * d)

variable {n : ℕ}

/-- The low digit comes first. -/
def value (b d : Fin n → ℤ) (R : Plane) : Plane :=
  (∑ i, M^[i.val] (term (b i) (d i))) + M^[n] R

def Binary (d : Fin n → ℤ) : Prop := ∀ i, d i = 0 ∨ d i = 1

def Signs (d : Fin n → ℤ) : Prop := ∀ i, d i = -1 ∨ d i = 1

theorem value_succ (b d : Fin (n+1) → ℤ) (R : Plane) :
    value b d R = term (b 0) (d 0) + M (value (b ∘ Fin.succ) (d ∘ Fin.succ) R) := by
  unfold value
  rw [Fin.sum_univ_succ, map_add, map_sum, add_assoc]
  simp only [Fin.val_zero, Function.iterate_zero_apply, Fin.val_succ,
    Function.iterate_succ_apply', Function.comp_apply]

theorem divide (b : ℤ) (T : Plane) :
    ∃ d : ℤ, ∃ Q : Plane, (d = 0 ∨ d = 1) ∧ term b d + M Q = T := by
  let d := T.1 % 2
  let y := -(T.1 / 2)
  refine ⟨d, (T.2 - y - b * d,y), by unfold d; omega, ?_⟩
  apply Prod.ext
  · change d + -2 * y = T.1
    unfold d y
    omega
  · change b * d + (T.2 - y - b * d + y) = T.2
    omega

theorem divide_unique {b d e : ℤ} {P Q : Plane}
    (hd : d = 0 ∨ d = 1) (he : e = 0 ∨ e = 1)
    (eq : term b d + M P = term b e + M Q) : d = e ∧ P = Q := by
  have x : d + -2 * P.2 = e + -2 * Q.2 := congrArg Prod.fst eq
  have y : b * d + (P.1 + P.2) = b * e + (Q.1 + Q.2) := congrArg Prod.snd eq
  have same : d = e := by omega
  rw [same] at y
  exact ⟨same, Prod.ext (by omega) (by omega)⟩

theorem binary_exists (b : Fin n → ℤ) (T : Plane) :
    ∃ d : Fin n → ℤ, ∃ R : Plane, Binary d ∧ value b d R = T := by
  induction n generalizing T with
  | zero => exact ⟨b,T,fun i => i.elim0,by simp [value]⟩
  | succ n ih =>
    obtain ⟨d,Q,hd,eq⟩ := divide (b 0) T
    obtain ⟨ds,R,hds,hR⟩ := ih (b ∘ Fin.succ) Q
    refine ⟨Fin.cons d ds,R,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero] using hd
      · simpa only [Fin.cons_succ] using hds j
    · rw [value_succ,Fin.cons_zero]
      have tail : (Fin.cons d ds : Fin (n+1) → ℤ) ∘ Fin.succ = ds :=
        funext fun j => Fin.cons_succ _ _ _
      rw [tail,hR,eq]

theorem binary_injective (b : Fin n → ℤ) {d e : Fin n → ℤ} {P Q : Plane}
    (hd : Binary d) (he : Binary e) (eq : value b d P = value b e Q) :
    d = e ∧ P = Q := by
  induction n with
  | zero => exact ⟨Subsingleton.elim _ _,by simpa [value] using eq⟩
  | succ n ih =>
    rw [value_succ,value_succ b e] at eq
    obtain ⟨head,tail⟩ := divide_unique (hd 0) (he 0) eq
    obtain ⟨rest,r⟩ := ih (b ∘ Fin.succ) (fun j => hd j.succ) (fun j => he j.succ) tail
    refine ⟨?_,r⟩
    funext i
    exact Fin.cases head (fun j => congrFun rest j) i

/-- Every integer target determines a unique binary string and remainder. -/
theorem radix (b : Fin n → ℤ) (T : Plane) :
    ∃! p : (Fin n → ℤ) × Plane, Binary p.1 ∧ value b p.1 p.2 = T := by
  obtain ⟨d,R,hd,hR⟩ := binary_exists b T
  refine ⟨(d,R),⟨hd,hR⟩,?_⟩
  rintro ⟨e,Q⟩ ⟨he,eq⟩
  obtain ⟨rfl,rfl⟩ := binary_injective b he hd (eq.trans hR.symm)
  rfl

private theorem term_twice {x d : ℤ} (b : ℤ) (h : x + 1 = d + d) :
    term b x + term b 1 = term b d + term b d := by
  apply Prod.ext h
  change b * x + b * 1 = b * d + b * d
  rw [← mul_add, ← mul_add, h]

private theorem twice (b x d : Fin n → ℤ) (R : Plane) (h : ∀ i, x i + 1 = d i + d i) :
    value b x R + value b (fun _ => 1) R = value b d R + value b d R := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    rw [value_succ, value_succ b (fun _ => 1), value_succ b d,
      add_add_add_comm, add_add_add_comm (term (b 0) (d 0)),
      term_twice _ (h 0), ← map_add, ← map_add]
    exact congrArg (fun v => (term (b 0) (d 0) + term (b 0) (d 0)) + M v)
      (ih (b ∘ Fin.succ) (x ∘ Fin.succ) (d ∘ Fin.succ) (fun i => h i.succ))

private def bit (x : Fin n → ℤ) (i : Fin n) : ℤ := (x i + 1) / 2

private theorem convert_signs {x : Fin n → ℤ} (hx : Signs x) :
    Binary (bit x) ∧ ∀ i, x i + 1 = bit x i + bit x i := by
  constructor <;> intro i <;> have := hx i <;> unfold bit <;> omega

/-- Adding the all-ones expansion and cancelling two reduces signed
uniqueness at fixed remainder to binary uniqueness. -/
theorem signed_injective (b : Fin n → ℤ) (R : Plane) {x y : Fin n → ℤ}
    (hx : Signs x) (hy : Signs y) (eq : value b x R = value b y R) : x = y := by
  obtain ⟨bx,dx⟩ := convert_signs hx
  obtain ⟨by',dy⟩ := convert_signs hy
  have doubled := twice b x (bit x) R dx
  rw [eq, twice b y (bit y) R dy] at doubled
  have same : value b (bit y) R = value b (bit x) R := by
    apply Prod.ext
    · have := congrArg Prod.fst doubled
      simp only [Prod.fst_add] at this
      omega
    · have := congrArg Prod.snd doubled
      simp only [Prod.snd_add] at this
      omega
  have bits := (binary_injective b by' bx same).1
  funext i
  exact add_right_cancel ((dx i).trans (by rw [← bits,dy]))

/-- Endpoints of the three edges of the triangle on the three directions. -/
def picks (a b c : Bool) (i : Fin 3) : Plane :=
  match i with
  | 0 => if a then (1,0) else (0,1)
  | 1 => if b then (0,1) else (1,1)
  | 2 => if c then (1,1) else (1,0)

/-- Two choices, one endpoint per edge, share a direction. -/
theorem shared : ∀ a b c x y z : Bool, ∃ i j, picks a b c i = picks x y z j := by
  decide +kernel

assert_kernel_only TetraStereo.Combinatorics.ContactRadix.value_succ
assert_kernel_only TetraStereo.Combinatorics.ContactRadix.divide
assert_kernel_only TetraStereo.Combinatorics.ContactRadix.divide_unique
assert_kernel_only TetraStereo.Combinatorics.ContactRadix.binary_exists
assert_kernel_only TetraStereo.Combinatorics.ContactRadix.binary_injective
assert_kernel_only TetraStereo.Combinatorics.ContactRadix.radix
assert_kernel_only TetraStereo.Combinatorics.ContactRadix.signed_injective
assert_kernel_only TetraStereo.Combinatorics.ContactRadix.shared

end TetraStereo.Combinatorics.ContactRadix
