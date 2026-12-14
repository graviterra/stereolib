import TetraStereo.Combinatorics.ContactSeven

/-! # Triangular recovery for a chain of seven-site factors

The physical weights are positive. Switching the eight previously negative
coefficients identifies a single copy with the signed equation in ContactSeven.
The chain code retains one terminal sign to distinguish simultaneous reversals.
-/

namespace TetraStereo.Combinatorics.ContactSevenChain

open ContactSeven

abbrev Five := Bool × Bool × Bool × Bool × Bool

def u (x : Five) : Bool := x.1 ^^ x.2.1 ^^ x.2.2.1 ^^ x.2.2.2.1 ^^ x.2.2.2.2

def word (x : Five) (p : Bool) : Word :=
  (p, x.1, x.2.1, x.2.2.1, p ^^ u x, x.2.2.2.1, x.2.2.2.2)

/-- Readings after switching to the signed equation. -/
def switched (x : Five) (p : Bool) : Word :=
  (!p, x.1, !x.2.1, !x.2.2.1, !(p ^^ u x), x.2.2.2.1, x.2.2.2.2)

def change (a : Word) : Word :=
  (a.1, !a.2.1, !a.2.2.1, !a.2.2.2.1, a.2.2.2.2.1, !a.2.2.2.2.2.1, a.2.2.2.2.2.2)

def positive (w a : Word) : ℤ :=
  pair 5 13 w.1 a.1 +
  pair 31 9 w.2.1 a.2.1 +
  pair 9 5 w.2.2.1 a.2.2.1 +
  pair 19 45 w.2.2.2.1 a.2.2.2.1 +
  pair 33 13 w.2.2.2.2.1 a.2.2.2.2.1 +
  pair 59 7 w.2.2.2.2.2.1 a.2.2.2.2.2.1 +
  pair 43 33 w.2.2.2.2.2.2 a.2.2.2.2.2.2

private theorem switch_pair (a b : ℤ) (x y : Bool) :
    pair a b x y = pair a (-b) (!x) y ∧
    pair a b x y = pair (-a) b (!x) (!y) ∧
    pair a b x y = pair (-a) (-b) x (!y) := by
  cases x <;> cases y <;> simp [pair, term]

def switchWord (w : Word) : Word :=
  (!w.1, w.2.1, !w.2.2.1, !w.2.2.2.1, !w.2.2.2.2.1, w.2.2.2.2.2.1, w.2.2.2.2.2.2)

theorem switch_total (w a : Word) :
    positive w a = total (switchWord w) (change a) := by
  simp only [positive, total, switchWord, change]
  rw [(switch_pair 5 13 _ _).1, (switch_pair 31 9 _ _).2.2,
    (switch_pair 9 5 _ _).2.1, (switch_pair 19 45 _ _).2.1,
    (switch_pair 33 13 _ _).1, (switch_pair 59 7 _ _).2.2]

private theorem even_switched : ∀ x p, parity (switched x p) = false := by decide +kernel

/-- Pinned first-arm choices. The data are checked against the equation below. -/
def base : Five → Bool → Word
  | (false, false, false, false, false), false => (false, true, false, false, true, false, true)
  | (false, false, false, false, false), true => (false, true, false, false, true, false, true)
  | (false, false, false, false, true), false => (false, true, false, false, false, true, true)
  | (false, false, false, false, true), true => (false, true, false, false, false, true, true)
  | (false, false, false, true, false), false => (false, false, true, false, false, true, true)
  | (false, false, false, true, false), true => (false, false, true, false, false, true, true)
  | (false, false, false, true, true), false => (false, false, true, false, true, true, true)
  | (false, false, false, true, true), true => (false, false, true, false, true, true, true)
  | (false, false, true, false, false), false => (false, true, true, true, false, false, true)
  | (false, false, true, false, false), true => (false, true, true, true, false, false, true)
  | (false, false, true, false, true), false => (false, true, true, true, true, false, true)
  | (false, false, true, false, true), true => (false, true, true, true, true, false, true)
  | (false, false, true, true, false), false => (false, false, true, true, true, false, true)
  | (false, false, true, true, false), true => (false, false, true, true, true, false, true)
  | (false, false, true, true, true), false => (false, true, true, false, false, false, true)
  | (false, false, true, true, true), true => (false, true, true, false, false, false, true)
  | (false, true, false, false, false), false => (false, false, true, true, false, false, true)
  | (false, true, false, false, false), true => (false, false, true, true, false, false, true)
  | (false, true, false, false, true), false => (false, false, true, true, true, false, true)
  | (false, true, false, false, true), true => (false, false, true, true, true, false, true)
  | (false, true, false, true, false), false => (false, true, false, true, true, false, false)
  | (false, true, false, true, false), true => (false, true, false, true, true, false, false)
  | (false, true, false, true, true), false => (false, true, false, true, false, false, false)
  | (false, true, false, true, true), true => (false, true, false, true, false, false, false)
  | (false, true, true, false, false), false => (false, false, false, false, true, true, false)
  | (false, true, true, false, false), true => (false, false, false, false, true, true, false)
  | (false, true, true, false, true), false => (false, false, false, false, false, true, false)
  | (false, true, true, false, true), true => (false, false, false, false, false, true, false)
  | (false, true, true, true, false), false => (false, true, false, false, false, true, false)
  | (false, true, true, true, false), true => (false, true, false, false, false, true, false)
  | (false, true, true, true, true), false => (false, false, false, true, true, true, false)
  | (false, true, true, true, true), true => (false, false, false, true, true, true, false)
  | (true, false, false, false, false), false => (false, false, false, true, false, false, true)
  | (true, false, false, false, false), true => (false, false, false, true, false, false, true)
  | (true, false, false, false, true), false => (false, false, false, true, true, false, true)
  | (true, false, false, false, true), true => (false, false, false, true, true, false, true)
  | (true, false, false, true, false), false => (false, true, true, true, true, false, false)
  | (true, false, false, true, false), true => (false, true, true, true, true, false, false)
  | (true, false, false, true, true), false => (false, true, true, true, false, false, false)
  | (true, false, false, true, true), true => (false, true, true, true, false, false, false)
  | (true, false, true, false, false), false => (false, true, false, true, true, true, false)
  | (true, false, true, false, false), true => (false, true, false, true, true, true, false)
  | (true, false, true, false, true), false => (false, true, false, true, false, true, false)
  | (true, false, true, false, true), true => (false, true, false, true, false, true, false)
  | (true, false, true, true, false), false => (false, true, true, false, false, true, false)
  | (true, false, true, true, false), true => (false, true, true, false, false, true, false)
  | (true, false, true, true, true), false => (false, true, false, false, true, false, false)
  | (true, false, true, true, true), true => (false, true, false, false, true, false, false)
  | (true, true, false, false, false), false => (false, true, true, false, true, false, true)
  | (true, true, false, false, false), true => (false, true, true, false, true, false, true)
  | (true, true, false, false, true), false => (false, true, true, false, false, true, true)
  | (true, true, false, false, true), true => (false, true, true, false, false, true, true)
  | (true, true, false, true, false), false => (false, false, false, false, false, true, true)
  | (true, true, false, true, false), true => (false, false, false, false, false, true, true)
  | (true, true, false, true, true), false => (false, false, false, false, true, true, true)
  | (true, true, false, true, true), true => (false, false, false, false, true, true, true)
  | (true, true, true, false, false), false => (false, false, true, false, true, true, false)
  | (true, true, true, false, false), true => (false, false, true, true, true, true, false)
  | (true, true, true, false, true), false => (false, false, true, false, false, true, false)
  | (true, true, true, false, true), true => (false, false, true, true, false, true, false)
  | (true, true, true, true, false), false => (false, false, false, true, true, false, true)
  | (true, true, true, true, false), true => (false, false, false, true, true, false, true)
  | (true, true, true, true, true), false => (false, false, true, true, true, true, false)
  | (true, true, true, true, true), true => (false, false, true, false, true, false, false)

theorem base_valid : ∀ x p, (base x p).1 = false ∧ positive (word x p) (base x p) = 0 := by
  decide +kernel

theorem all_lifts (x : Five) (p : Bool) (a : Word) :
    positive (word x p) a = 0 ↔ a = base x p ∨ a = reverse (base x p) := by
  obtain ⟨s, _, hs⟩ := even_lifts _ (even_switched x p)
  have hb := (base_valid x p).2
  have e : switchWord (word x p) = switched x p := by rfl
  rw [switch_total, e, hs] at hb ⊢
  have inv : ∀ v, change (change v) = v := by intro v; simp [change]
  have comm : ∀ v, change (reverse v) = reverse (change v) := by intro v; rfl
  have eq : ∀ b, change a = change b ↔ a = b := fun b =>
    ⟨fun h => by simpa only [inv] using congrArg change h, congrArg change⟩
  rcases hb with h | h
  · rw [← h, ← comm, eq, eq]
  · have h' : s = reverse (change (base x p)) := by rw [h, reverse_twice]
    rw [h', reverse_twice, ← comm, eq, eq, or_comm]

def g (x : Five) : Bool :=
  arm (word x false) (base x false) (0,true) ^^ arm (word x false) (base x false) (4,true)

def h (x : Five) (p : Bool) : Bool :=
  arm (word x p) (base x p) (1,false) ^^ arm (word x p) (base x p) (3,false)

theorem g_invariant : ∀ x p, (arm (word x p) (base x p) (0,true) ^^
    arm (word x p) (base x p) (4,true)) = g x := by decide +kernel

private def cube : List Five := do
  let a ← [false,true]
  let b ← [false,true]
  let c ← [false,true]
  let d ← [false,true]
  let e ← [false,true]
  return (a,b,c,d,e)

theorem h_count :
    (cube.filter (fun x => h x false)).length + (cube.filter (fun x => h x true)).length = 33 := by
  decide +kernel

theorem h_difference_odd :
    (cube.filter (fun x => h x false ^^ h x true)).length % 2 = 1 := by decide +kernel

/-- One factor with a bit q recording the orientation of its first arm. -/
structure Copy where
  x : Five
  p : Bool
  q : Bool

def signs (a : Copy) : Word :=
  if a.q then reverse (base a.x a.p) else base a.x a.p

def port (a : Copy) := arm (word a.x a.p) (signs a)

theorem signs_valid (a : Copy) : positive (word a.x a.p) (signs a) = 0 := by
  rw [all_lifts]
  unfold signs
  split <;> simp

theorem positive_even (w a : Word) (h : positive w a = 0) : parity w = false := by
  have same : ∀ v, parity (switchWord v) = parity v := by decide +kernel
  rw [switch_total] at h
  cases e : parity w with
  | false => rfl
  | true => exact (odd_no_lift _ ((same w).trans e) _ h).elim

def extract (w : Word) : Five := (w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.2.1, w.2.2.2.2.2.2)

theorem factor_complete (w a : Word) (h : positive w a = 0) :
    ∃ c : Copy, word c.x c.p = w ∧ signs c = a := by
  have eq : ∀ v : Word, parity v = false → word (extract v) v.1 = v := by
    rintro ⟨a,b,c,d,e,f,g⟩
    simp only [word, extract, u, Prod.mk.injEq, true_and, and_true, parity]
    revert a b c d e f g
    decide +kernel
  have hw := eq w (positive_even w a h)
  have ha : positive (word (extract w) w.1) a = 0 := by rw [hw, h]
  rcases (all_lifts _ _ _).mp ha with e | e
  · exact ⟨⟨extract w, w.1, false⟩, hw, e.symm⟩
  · exact ⟨⟨extract w, w.1, true⟩, hw, e.symm⟩

private theorem port_eq (a : Copy) (i : Arm) :
    port a i = (arm (word a.x a.p) (base a.x a.p) i ^^ a.q) := by
  unfold port signs
  cases a.q <;> simp [reverse_arm]

private theorem pair_port (a : Copy) (i j : Arm) :
    (port a i ^^ port a j) =
      (arm (word a.x a.p) (base a.x a.p) i ^^ arm (word a.x a.p) (base a.x a.p) j) := by
  rw [port_eq, port_eq]
  exact (show ∀ x y z : Bool, (x ^^ z ^^ (y ^^ z)) = (x ^^ y) by decide) _ _ _

theorem g_ports (a : Copy) : (port a (0,true) ^^ port a (4,true)) = g a.x := by
  rw [pair_port, g_invariant]

theorem h_ports (a : Copy) : (port a (1,false) ^^ port a (3,false)) = h a.x a.p :=
  pair_port a _ _

/-- Four cross-pair readings between adjacent copies. -/
def left (a b : Copy) := port a (0,true) ^^ port b (1,false)
def right (a b : Copy) := port a (4,true) ^^ port b (1,true)
def third (a b : Copy) := port a (0,false) ^^ port b (3,false)
def fourth (a b : Copy) := port a (4,false) ^^ port b (3,true)

private theorem exchange (x y z w : Bool) :
    (x ^^ y ^^ (z ^^ w)) = (x ^^ z ^^ (y ^^ w)) := by
  revert x y z w
  decide

private theorem first_port (a : Copy) : port a (0,true) = (a.q ^^ a.p) := by
  rw [port_eq]
  change ((base a.x a.p).1 ^^ (true && a.p) ^^ a.q) = _
  rw [(base_valid a.x a.p).1]
  simp [Bool.xor_comm]

theorem bridge (a b : Copy) :
    (left a b ^^ right a b) = (g a.x ^^ b.x.1) ∧
    (third a b ^^ fourth a b) = (u a.x ^^ g a.x ^^ b.x.2.2.1) ∧
    (left a b ^^ third a b) = (a.p ^^ h b.x b.p) := by
  have e : (port a (0,false) ^^ port a (4,false)) = (u a.x ^^ g a.x) := by
    have r : (port a (0,false) ^^ port a (0,true)) = a.p := reading _ _ 0
    have s : (port a (4,false) ^^ port a (4,true)) = (a.p ^^ u a.x) := reading _ _ 4
    rw [← g_ports]
    rw [← r] at s
    have rule : ∀ i j k l m : Bool, (k ^^ l) = (i ^^ j ^^ m) →
        (i ^^ k) = (m ^^ (j ^^ l)) := by decide
    exact rule _ _ _ _ _ s
  unfold left right third fourth
  constructor
  · rw [exchange, g_ports]
    exact congrArg (fun z => g a.x ^^ z) (reading (word b.x b.p) (signs b) 1)
  constructor
  · rw [exchange, e]
    exact congrArg (fun z => u a.x ^^ g a.x ^^ z) (reading (word b.x b.p) (signs b) 3)
  · rw [exchange, h_ports, Bool.xor_comm (port a (0,true))]
    exact congrArg (fun z => z ^^ h b.x b.p) (reading (word a.x a.p) (signs a) 0)

/-- The same shape stores either the original copies or their code.
In a nonterminal code entry the fields are Z, C and the left bridge bit.
At the last entry they are Z, P and one overall orientation bit. -/
inductive Chain where
  | last (a : Copy)
  | next (a : Copy) (tail : Chain)

def head : Chain → Copy
  | .last a | .next a _ => a

def shift (v : Bool) (x : Five) : Five :=
  (v ^^ x.1, x.2.1, v ^^ x.2.2.1, x.2.2.2.1, x.2.2.2.2)

theorem shift_twice (v : Bool) (x : Five) : shift v (shift v x) = x := by
  simp [shift]

theorem shift_sum : ∀ v x, u (shift v x) = u x := by decide +kernel

/-- Start with v = false. Subsequent shifts are the preceding g-values. -/
def encodeChain (v : Bool) : Chain → Chain
  | .last a => .last ⟨shift v a.x, a.p, a.q⟩
  | .next a t => .next ⟨shift v a.x, left a (head t) ^^ third a (head t), left a (head t)⟩
      (encodeChain (g a.x) t)

def decodeChain (v : Bool) : Chain → Chain
  | .last a => .last ⟨shift v a.x, a.p, a.q⟩
  | .next a t =>
    let x := shift v a.x
    let rest := decodeChain (g x) t
    let b := head rest
    let p := a.p ^^ h b.x b.p
    .next ⟨x, p, a.q ^^ port b (1,false) ^^ p⟩ rest

theorem recover (c : Chain) (v : Bool) : decodeChain v (encodeChain v c) = c := by
  induction c generalizing v with
  | last a => simp [encodeChain, decodeChain, shift_twice]
  | next a t ih =>
    simp only [encodeChain, decodeChain, shift_twice, ih, (bridge a (head t)).2.2]
    simp [left, first_port]

theorem realize (c : Chain) (v : Bool) : encodeChain v (decodeChain v c) = c := by
  induction c generalizing v with
  | last a => simp [encodeChain, decodeChain, shift_twice]
  | next a t ih =>
    have law : ∀ a b, (left a b ^^ third a b) = (a.p ^^ h b.x b.p) :=
      fun a b => (bridge a b).2.2
    simp only [decodeChain, encodeChain, shift_twice, ih, law]
    simp [left, first_port]

def turn (a : Copy) : Copy := ⟨a.x, a.p, !a.q⟩

theorem turn_port (a : Copy) (i : Arm) : port (turn a) i = !port a i := by
  rw [port_eq, port_eq]
  simp [turn]

def reversal : Chain → Chain
  | .last a => .last (turn a)
  | .next a t => .next (turn a) (reversal t)

def flipLast : Chain → Chain
  | .last a => .last (turn a)
  | .next a t => .next a (flipLast t)

def forget : Chain → Chain
  | .last a => .last ⟨a.x, a.p, false⟩
  | .next a t => .next a (forget t)

private theorem turn_head (c : Chain) : head (reversal c) = turn (head c) := by
  cases c <;> rfl

theorem reverse_code (c : Chain) (v : Bool) :
    encodeChain v (reversal c) = flipLast (encodeChain v c) := by
  induction c generalizing v with
  | last a => rfl
  | next a t ih =>
    simp only [reversal, encodeChain, flipLast, turn_head, left, third, turn_port]
    simp [turn, ih]

theorem forget_iff (c d : Chain) :
    forget c = forget d ↔ c = d ∨ c = flipLast d := by
  induction c generalizing d with
  | last a =>
    cases d with
    | last b =>
      rcases a with ⟨x, p, q⟩
      rcases b with ⟨y, r, s⟩
      cases q <;> cases s <;> simp [forget, flipLast, turn]
    | next => simp [forget, flipLast]
  | next a t ih =>
    cases d with
    | last => simp [forget, flipLast]
    | next b s => simp [forget, ih, flipLast, and_or_left]

/-- Independent coordinates of the readings, with the terminal sign removed. -/
def visible (c : Chain) := forget (encodeChain false c)

theorem same_readings (c d : Chain) :
    visible c = visible d ↔ c = d ∨ c = reversal d := by
  have inj : Function.Injective (encodeChain false) := by
    intro a b h
    simpa only [recover] using congrArg (decodeChain false) h
  unfold visible
  rw [forget_iff, ← reverse_code, inj.eq_iff, inj.eq_iff]

theorem reversal_ne (c : Chain) : reversal c ≠ c := by
  have ne : ∀ a, turn a ≠ a := by
    rintro ⟨x,p,q⟩
    cases q <;> simp [turn]
  cases c <;> simp [reversal, ne]

/-- For every positive chain length and arbitrary independent reading bits,
the two lifts differ exactly by simultaneous reversal. -/
theorem chain_lifts (z : Chain) :
    ∃ c, reversal c ≠ c ∧ ∀ d, visible d = forget z ↔ d = c ∨ d = reversal c := by
  refine ⟨decodeChain false z, reversal_ne _, fun d => ?_⟩
  have e : visible (decodeChain false z) = forget z := by rw [visible, realize]
  rw [← e, same_readings]

/-- Change the final P-coordinate, keeping all other encoded bits fixed. -/
def changeP : Chain → Chain
  | .last a => .last ⟨a.x, !a.p, a.q⟩
  | .next a t => .next a (changeP t)

def slope (x : Five) : Bool := h x false ^^ h x true

/-- Boolean product over all factors, in the forward-recovered X-coordinates. -/
def coefficient (v : Bool) : Chain → Bool
  | .last a => slope (shift v a.x)
  | .next a t => slope (shift v a.x) && coefficient (g (shift v a.x)) t

def firstH (v : Bool) (z : Chain) : Bool :=
  let a := head (decodeChain v z)
  h a.x a.p

private theorem step_difference (x : Five) (c a b : Bool) :
    (h x (c ^^ a) ^^ h x (c ^^ b)) = (slope x && (a ^^ b)) := by
  cases c <;> cases a <;> cases b <;> simp [slope, Bool.xor_comm]

/-- The derivative of the first h in the terminal P bit is the product of
the single-copy slopes. This holds without specifying the chain length. -/
theorem derivative_product (z : Chain) (v : Bool) :
    (firstH v (changeP z) ^^ firstH v z) = coefficient v z := by
  induction z generalizing v with
  | last a =>
    simp only [firstH, changeP, decodeChain, head, coefficient, slope]
    cases a.p <;> simp [Bool.xor_comm]
  | next a t ih =>
    change (h (shift v a.x) (a.p ^^ firstH (g (shift v a.x)) (changeP t)) ^^
      h (shift v a.x) (a.p ^^ firstH (g (shift v a.x)) t)) = _
    rw [step_difference, ih, coefficient]

end TetraStereo.Combinatorics.ContactSevenChain
assert_kernel_only TetraStereo.Combinatorics.ContactSevenChain.switch_total
assert_kernel_only TetraStereo.Combinatorics.ContactSevenChain.base_valid
assert_kernel_only TetraStereo.Combinatorics.ContactSevenChain.all_lifts
assert_kernel_only TetraStereo.Combinatorics.ContactSevenChain.g_invariant
assert_kernel_only TetraStereo.Combinatorics.ContactSevenChain.h_count
assert_kernel_only TetraStereo.Combinatorics.ContactSevenChain.h_difference_odd
assert_kernel_only TetraStereo.Combinatorics.ContactSevenChain.signs_valid
assert_kernel_only TetraStereo.Combinatorics.ContactSevenChain.g_ports
assert_kernel_only TetraStereo.Combinatorics.ContactSevenChain.h_ports
assert_kernel_only TetraStereo.Combinatorics.ContactSevenChain.bridge
assert_kernel_only TetraStereo.Combinatorics.ContactSevenChain.shift_twice
assert_kernel_only TetraStereo.Combinatorics.ContactSevenChain.shift_sum
assert_kernel_only TetraStereo.Combinatorics.ContactSevenChain.recover
assert_kernel_only TetraStereo.Combinatorics.ContactSevenChain.realize
assert_kernel_only TetraStereo.Combinatorics.ContactSevenChain.turn_port
assert_kernel_only TetraStereo.Combinatorics.ContactSevenChain.reverse_code
assert_kernel_only TetraStereo.Combinatorics.ContactSevenChain.forget_iff
assert_kernel_only TetraStereo.Combinatorics.ContactSevenChain.same_readings
assert_kernel_only TetraStereo.Combinatorics.ContactSevenChain.reversal_ne
assert_kernel_only TetraStereo.Combinatorics.ContactSevenChain.chain_lifts
assert_kernel_only TetraStereo.Combinatorics.ContactSevenChain.positive_even
assert_kernel_only TetraStereo.Combinatorics.ContactSevenChain.factor_complete
assert_kernel_only TetraStereo.Combinatorics.ContactSevenChain.derivative_product
