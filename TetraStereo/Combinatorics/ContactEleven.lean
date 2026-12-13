import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Ring
import TetraStereo.KernelOnly

/-! # Exact support counts for two ternary equations

The first list entry supplies the low bit of the support mask.
Successive reductions modulo five leave four free coordinates in
each example, so both finite checks use only 81 candidate rows.
-/

namespace TetraStereo.Combinatorics.ContactEleven

def mask : List ℤ → ℕ
  | [] => 0
  | x :: xs => (if x = 0 then 0 else 1) + 2 * mask xs

def Ternary (xs : List ℤ) : Prop := ∀ x ∈ xs, -1 ≤ x ∧ x ≤ 1

instance (xs : List ℤ) : Decidable (Ternary xs) := by unfold Ternary; infer_instance

def dot : List ℤ → List ℤ → ℤ
  | x :: xs, y :: ys => x*y + dot xs ys
  | _, _ => 0

def Attained (weights : List ℤ) (m : ℕ) : Prop :=
  ∃ xs, xs.length = weights.length ∧ Ternary xs ∧ dot weights xs = 0 ∧ mask xs = m

def weights11 : List ℤ := [-19500,16246,3224,-12521,1,5,25,125,625,3125,15625]
def weights7 : List ℤ := [1,5,6,25,26,30,31]

def row11 (a b c d : ℤ) := [a,b,c,d,-b+c+d,b-d,c+d,a-c,a-b,a-c-d,a-b+d]
def row7 (c e f g : ℤ) := [-c-e-g,-c-f-g,c,-e-f-g,e,f,g]

private theorem strip (x y : ℤ) (lo : -4 ≤ x) (hi : x ≤ 4) :
    x + 5*y = 0 ↔ x = 0 ∧ y = 0 := by omega

/-- The displayed weights are the seven residuals packed in base five.
No nonzero residual can have magnitude five on a ternary row. -/
theorem reduce11 (a b c d e f g h i j k : ℤ) (ok : Ternary [a,b,c,d,e,f,g,h,i,j,k]) :
    dot weights11 [a,b,c,d,e,f,g,h,i,j,k] = 0 ↔
      [a,b,c,d,e,f,g,h,i,j,k] = row11 a b c d := by
  have eq : dot weights11 [a,b,c,d,e,f,g,h,i,j,k] =
      (e-(-b+c+d)) + 5*((f-(b-d)) + 5*((g-(c+d)) + 5*((h-(a-c)) +
      5*((i-(a-b)) + 5*((j-(a-c-d)) + 5*(k-(a-b+d))))))) := by
    simp only [weights11,dot]
    ring
  simp [Ternary] at ok
  rw [eq]
  rw [strip (e-(-b+c+d)) _ (by omega) (by omega),
      strip (f-(b-d)) _ (by omega) (by omega),
      strip (g-(c+d)) _ (by omega) (by omega),
      strip (h-(a-c)) _ (by omega) (by omega),
      strip (i-(a-b)) _ (by omega) (by omega),
      strip (j-(a-c-d)) _ (by omega) (by omega)]
  simp only [row11,List.cons.injEq, and_true, true_and]
  omega

theorem reduce7 (a b c d e f g : ℤ) (ok : Ternary [a,b,c,d,e,f,g]) :
    dot weights7 [a,b,c,d,e,f,g] = 0 ↔ [a,b,c,d,e,f,g] = row7 c e f g := by
  have eq : dot weights7 [a,b,c,d,e,f,g] =
      (a+c+e+g) + 5*((b+c+f+g) + 5*(d+e+f+g)) := by
    simp only [weights7,dot]
    ring
  simp [Ternary] at ok
  rw [eq]
  rw [strip (a+c+e+g) _ (by omega) (by omega),strip (b+c+f+g) _ (by omega) (by omega)]
  simp only [row7,List.cons.injEq, and_true, true_and]
  omega

def digits : List ℤ := [-1,0,1]

def supports (r : ℤ → ℤ → ℤ → ℤ → List ℤ) : Finset ℕ :=
  let rows := digits.flatMap fun a => digits.flatMap fun b =>
    digits.flatMap fun c => digits.map fun d => r a b c d
  ((rows.filter fun xs => decide (Ternary xs)).map mask).toFinset

private theorem mem_supports (r : ℤ → ℤ → ℤ → ℤ → List ℤ) (m : ℕ) :
    m ∈ supports r ↔ ∃ a ∈ digits, ∃ b ∈ digits, ∃ c ∈ digits, ∃ d ∈ digits,
      Ternary (r a b c d) ∧ mask (r a b c d) = m := by
  simp only [supports,List.mem_toFinset,List.mem_map,List.mem_filter,List.mem_flatMap,
    decide_eq_true_eq]
  constructor
  · rintro ⟨_,⟨⟨a,ha,b,hb,c,hc,d,hd,rfl⟩,ok⟩,eq⟩
    exact ⟨a,ha,b,hb,c,hc,d,hd,ok,eq⟩
  · rintro ⟨a,ha,b,hb,c,hc,d,hd,ok,eq⟩
    exact ⟨_,⟨⟨a,ha,b,hb,c,hc,d,hd,rfl⟩,ok⟩,eq⟩

/-- Evaluate the binary dot product of the three low bits. -/
def inner (u x : ℕ) : ℤ :=
  let p := u &&& x
  ((p%2 + (p/2)%2 + (p/4)%2)%2 : ℕ)

def code (labels : List ℕ) : Finset ℕ :=
  ((List.range 8).map (fun u => mask (labels.map (inner u)))).toFinset

def simplex11 := code [1,2,3,4,5,6,7,2,3,6,7]
def simplex7 := code [1,2,3,4,5,6,7]
def hamming := simplex7 ∪ simplex7.image (fun n => 127 - n)
def extras : Finset ℕ := {103,724,842,1196,1330,1921}

/-- Kernel computation on the four free coordinates. -/
theorem table11 : supports row11 = simplex11 ∪ extras := by decide

theorem table7 : supports row7 = hamming.erase 52 := by decide

theorem counts11 : simplex11.card = 8 ∧ extras.card = 6 ∧
    (simplex11 ∩ extras).card = 0 ∧ (simplex11 ∪ extras).card = 14 := by decide

theorem counts7 : simplex7.card = 8 ∧ hamming.card = 16 ∧ 52 ∈ hamming ∧
    52 ∉ simplex7 ∧ ((hamming.erase 52) \ simplex7).card = 7 := by decide

private theorem head {xs : List ℤ} (n : ℕ) (h : xs.length = n+1) :
    ∃ x ys, xs = x :: ys ∧ ys.length = n := by
  cases xs with
  | nil => simp at h
  | cons x ys => exact ⟨x,ys,rfl,Nat.succ.inj h⟩

private theorem digit {x : ℤ} {xs : List ℤ} (ok : Ternary xs) (h : x ∈ xs) : x ∈ digits := by
  have bound := ok x h
  simp [digits]
  omega

/-- The eleven-site ternary equation accepts every repeated-label
simplex word and precisely the six additional masks listed above. -/
theorem eleven (m : ℕ) : Attained weights11 m ↔ m ∈ simplex11 ∪ extras := by
  rw [← table11,mem_supports]
  constructor
  · rintro ⟨xs,len,ok,eq,hm⟩
    obtain ⟨a,xa,rfl,ha⟩ := head 10 len
    obtain ⟨b,xb,rfl,hb⟩ := head 9 ha
    obtain ⟨c,xc,rfl,hc⟩ := head 8 hb
    obtain ⟨d,xd,rfl,hd⟩ := head 7 hc
    obtain ⟨e,xe,rfl,he⟩ := head 6 hd
    obtain ⟨f,xf,rfl,hf⟩ := head 5 he
    obtain ⟨g,xg,rfl,hg⟩ := head 4 hf
    obtain ⟨h,xh,rfl,hh⟩ := head 3 hg
    obtain ⟨i,xi,rfl,hi⟩ := head 2 hh
    obtain ⟨j,xj,rfl,hj⟩ := head 1 hi
    obtain ⟨k,xk,rfl,hk⟩ := head 0 hj
    have := List.length_eq_zero_iff.mp hk
    subst xk
    refine ⟨a,digit ok (by simp),b,digit ok (by simp),c,digit ok (by simp),
      d,digit ok (by simp),?_⟩
    rw [← (reduce11 _ _ _ _ _ _ _ _ _ _ _ ok).mp eq]
    exact ⟨ok,hm⟩
  · rintro ⟨a,_,b,_,c,_,d,_,ok,hm⟩
    exact ⟨row11 a b c d,rfl,ok,(reduce11 _ _ _ _ _ _ _ _ _ _ _ ok).mpr rfl,hm⟩

/-- The seven-site weights miss exactly mask 52 from the Hamming code. -/
theorem seven (m : ℕ) : Attained weights7 m ↔ m ∈ hamming.erase 52 := by
  rw [← table7,mem_supports]
  constructor
  · rintro ⟨xs,len,ok,eq,hm⟩
    obtain ⟨a,xa,rfl,ha⟩ := head 6 len
    obtain ⟨b,xb,rfl,hb⟩ := head 5 ha
    obtain ⟨c,xc,rfl,hc⟩ := head 4 hb
    obtain ⟨d,xd,rfl,hd⟩ := head 3 hc
    obtain ⟨e,xe,rfl,he⟩ := head 2 hd
    obtain ⟨f,xf,rfl,hf⟩ := head 1 he
    obtain ⟨g,xg,rfl,hg⟩ := head 0 hf
    have := List.length_eq_zero_iff.mp hg
    subst xg
    refine ⟨c,digit ok (by simp),e,digit ok (by simp),f,digit ok (by simp),
      g,digit ok (by simp),?_⟩
    rw [← (reduce7 _ _ _ _ _ _ _ ok).mp eq]
    exact ⟨ok,hm⟩
  · rintro ⟨c,_,e,_,f,_,g,_,ok,hm⟩
    exact ⟨row7 c e f g,rfl,ok,(reduce7 _ _ _ _ _ _ _ ok).mpr rfl,hm⟩

assert_kernel_only TetraStereo.Combinatorics.ContactEleven.reduce11
assert_kernel_only TetraStereo.Combinatorics.ContactEleven.reduce7
assert_kernel_only TetraStereo.Combinatorics.ContactEleven.table11
assert_kernel_only TetraStereo.Combinatorics.ContactEleven.table7
assert_kernel_only TetraStereo.Combinatorics.ContactEleven.counts11
assert_kernel_only TetraStereo.Combinatorics.ContactEleven.counts7
assert_kernel_only TetraStereo.Combinatorics.ContactEleven.eleven
assert_kernel_only TetraStereo.Combinatorics.ContactEleven.seven

end TetraStereo.Combinatorics.ContactEleven
