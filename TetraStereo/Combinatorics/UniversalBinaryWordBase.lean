import TetraStereo.Combinatorics.HexagonRuntimeMeter

/-!
# Boolean circuits on unequal, zero-extended little-endian words

The widths are public. Wire routing, fan-out, constants and the choice of
which width to unroll are free. Every data operation uses two-input XOR,
AND, OR or one-input NOT. Costs count these gates, with both Boolean inputs
evaluated. List spines, slicing and cost arithmetic are circuit construction,
independent of input bits. This is not a count of host instructions.
-/

namespace TetraStereo.Combinatorics.Universal.Binary
open HexagonCage.Runtime

abbrev Word := List Bool

def digit (x : Bool) : ℕ := if x then 1 else 0

def val : Word → ℕ
  | [] => 0
  | x :: xs => digit x + 2 * val xs

theorem val_lt (a : Word) : val a < 2 ^ a.length := by
  induction a with
  | nil => decide
  | cons x xs ih =>
    rw [val,List.length_cons,pow_succ]
    cases x <;> simp only [digit,Bool.false_eq_true,if_false,if_true] <;> omega

theorem val_take (a : Word) (k : ℕ) (h : val a < 2^k) : val (a.take k) = val a := by
  induction k generalizing a with
  | zero => simp only [pow_zero] at h; simp only [List.take_zero,val]; omega
  | succ n ih =>
    cases a with
    | nil => rfl
    | cons x xs =>
      rw [val,pow_succ] at h
      rw [List.take_succ_cons,val,ih xs (by omega),val]

private theorem split_val (a : Word) :
    val a = digit (a.headD false) + 2 * val a.tail := by cases a <;> rfl

/-- Two XOR gates, two AND gates, one OR gate. -/
private def full (x y c : Bool) : Bool × Bool :=
  let t := Bool.xor x y
  (Bool.xor t c, (x && y) || (t && c))

private theorem full_ok (x y c : Bool) :
    digit (full x y c).1 + 2 * digit (full x y c).2 = digit x + digit y + digit c := by
  cases x <;> cases y <;> cases c <;> decide

private def ripple : ℕ → Bool → Word → Word → Meter Word
  | 0, c, _, _ => ⟨[c],0⟩
  | n+1, c, a, b =>
    let p := full (a.headD false) (b.headD false) c
    let r := ripple n p.2 a.tail b.tail
    ⟨p.1 :: r.out, r.steps + 5⟩

private theorem ripple_ok (n : ℕ) (c : Bool) (a b : Word)
    (ha : a.length ≤ n) (hb : b.length ≤ n) :
    val (ripple n c a b).out = val a + val b + digit c := by
  induction n generalizing a b c with
  | zero =>
    have ea : a = [] := List.length_eq_zero_iff.mp (by omega)
    have eb : b = [] := List.length_eq_zero_iff.mp (by omega)
    simp [ea,eb,ripple,val]
  | succ n ih =>
    simp only [ripple,val]
    rw [ih _ _ _ (by simp only [List.length_tail]; omega)
      (by simp only [List.length_tail]; omega)]
    have h := full_ok (a.headD false) (b.headD false) c
    have x := split_val a
    have y := split_val b
    omega

private theorem ripple_size (n : ℕ) (c : Bool) (a b : Word) :
    (ripple n c a b).out.length = n+1 ∧ (ripple n c a b).steps = 5*n := by
  induction n generalizing c a b with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨k,h⟩ := ih (full (a.headD false) (b.headD false) c).2 a.tail b.tail
    simp only [ripple,List.length_cons,k,h,Nat.mul_succ,and_self]

def add (a b : Word) : Meter Word := ripple (max a.length b.length) false a b

theorem add_val (a b : Word) : val (add a b).out = val a + val b := by
  rw [add,ripple_ok _ _ _ _ (le_max_left _ _) (le_max_right _ _)]
  rfl

theorem add_size (a b : Word) :
    (add a b).out.length = max a.length b.length + 1 ∧
    (add a b).steps = 5 * max a.length b.length :=
  ripple_size _ _ _ _

theorem add_length (a b : Word) : (add a b).out.length ≤ max a.length b.length + 1 :=
  (add_size a b).1.le

theorem add_steps (a b : Word) : (add a b).steps ≤ 20*(a.length+b.length+1) := by
  rw [(add_size a b).2]
  omega

/-- Borrow from the next column. Two NOTs, two ANDs, one XOR, one OR. -/
private def borrow (x y c : Bool) : Bool :=
  ((!x) && y) || ((!(Bool.xor x y)) && c)

private theorem borrow_ok (x y c : Bool) (m n : ℕ) :
    m < n + digit (borrow x y c) ↔ digit x + 2*m < digit y + 2*n + digit c := by
  cases x <;> cases y <;> cases c <;> simp [borrow,digit] <;> omega

private def cmp : ℕ → Bool → Word → Word → Meter Bool
  | 0, c, _, _ => ⟨c,0⟩
  | n+1, c, a, b =>
    let r := cmp n (borrow (a.headD false) (b.headD false) c) a.tail b.tail
    ⟨r.out,r.steps + 6⟩

private theorem cmp_ok (n : ℕ) (c : Bool) (a b : Word)
    (ha : a.length ≤ n) (hb : b.length ≤ n) :
    ((cmp n c a b).out = true ↔ val a < val b + digit c) ∧
    (cmp n c a b).steps = 6*n := by
  induction n generalizing a b c with
  | zero =>
    have ea : a = [] := List.length_eq_zero_iff.mp (by omega)
    have eb : b = [] := List.length_eq_zero_iff.mp (by omega)
    cases c <;> simp [ea,eb,cmp,val,digit]
  | succ n ih =>
    obtain ⟨h,k⟩ := ih (borrow (a.headD false) (b.headD false) c)
      a.tail b.tail (by simp only [List.length_tail]; omega) (by simp only [List.length_tail]; omega)
    simp only [cmp,h,borrow_ok,k]
    rw [← split_val a,← split_val b]
    omega

def less (a b : Word) : Meter Bool := cmp (max a.length b.length) false a b

theorem less_iff (a b : Word) : (less a b).out = true ↔ val a < val b :=
  (cmp_ok _ false a b (le_max_left _ _) (le_max_right _ _)).1

theorem less_cost (a b : Word) : (less a b).steps = 6 * max a.length b.length :=
  (cmp_ok _ false a b (le_max_left _ _) (le_max_right _ _)).2

theorem less_steps (a b : Word) : (less a b).steps ≤ 20*(a.length+b.length+1) := by
  rw [less_cost]
  omega

def equal (a b : Word) : Meter Bool :=
  let x := less a b
  let y := less b a
  ⟨!(x.out || y.out),x.steps+y.steps+2⟩

theorem equal_iff (a b : Word) : (equal a b).out = true ↔ val a = val b := by
  simp [equal,← Bool.not_eq_true,less_iff]
  omega

theorem equal_steps (a b : Word) : (equal a b).steps ≤ 20*(a.length+b.length+1) := by
  simp only [equal,less_cost]
  omega

assert_kernel_only val_lt
assert_kernel_only add_val
assert_kernel_only add_size
assert_kernel_only add_length
assert_kernel_only add_steps
assert_kernel_only less_iff
assert_kernel_only less_steps
assert_kernel_only equal_iff
assert_kernel_only equal_steps

end TetraStereo.Combinatorics.Universal.Binary
