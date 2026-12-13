import Mathlib.Algebra.Field.ZMod
import TetraStereo.Combinatorics.ContactFeedback

/-! # Integer equations for two- and three-input XOR gates

A missing input denotes zero. Sites read the XOR of two potentials,
possibly with a fixed external offset. A separate internal flip changes
the difference equation, and is undone on the reported pair of signs.
The gate equations use the same pairs, through their half-sums.
-/

namespace TetraStereo.Combinatorics.ContactGates

open Finset ContactXor ContactPerturb ContactFeedback

variable {I J P : Type*}

structure Gate (P : Type*) where
  x : P
  y : P
  z : Option P
  out : P

structure Site (P : Type*) where
  x : Option P
  y : Option P

def read (p : P → Bool) : Option P → Bool
  | none => false
  | some x => p x

def check (q : Gate P) (p : P → Bool) :=
  p q.x ^^ p q.y ^^ read p q.z ^^ p q.out

def label (a : Site P) (p : P → Bool) := read p a.x ^^ read p a.y

def residue (q : Gate P) (p : P → ℤ) := p q.x + p q.y + atEnd p q.z - p q.out

def diff (a : Site P) (flip : Bool) (g : ℤ) (p : P → ℤ) :=
  if flip then atEnd p a.x + atEnd p a.y - g else atEnd p a.x - atEnd p a.y

def oddBit (x : ℤ) := decide (x % 2 = 1)

def reduce (p : P → ℤ) (x : P) := oddBit (p x)

def scalar (b : Bool) : ZMod 2 := if b then 1 else 0

def L (q : Gate P) (p : P → Bool) := scalar (check q p)
def X (a : Site P) (p : P → Bool) := scalar (label a p)

private theorem binary : (1 : ZMod 2) + 1 = 0 := by decide

private theorem odd_add (a b : ℤ) : oddBit (a+b) = (oddBit a ^^ oddBit b) := by
  by_cases ha : a % 2 = 1 <;> by_cases hb : b % 2 = 1 <;>
    simp [oddBit,ha,hb] <;> omega

private theorem odd_sub (a b : ℤ) : oddBit (a-b) = (oddBit a ^^ oddBit b) := by
  rw [← odd_add]
  unfold oddBit
  congr 1
  exact propext (by omega)

private theorem pin (p : P → ℤ) (x : Option P) : oddBit (atEnd p x) = read (reduce p) x := by
  cases x <;> rfl

private theorem scalar_zero (b : Bool) : scalar b = 0 ↔ b = false := by
  cases b <;> simp [scalar]

private theorem unbit (p : P → Bool) : reduce (bit p) = p := by
  funext i
  cases h : p i <;> simp [reduce,oddBit,bit,h]

/-- A gate evaluated at integer potentials reduces to its XOR check. -/
theorem gate_parity (q : Gate P) (p : P → ℤ) :
    L q (reduce p) = if residue q p % 2 = 0 then 0 else 1 := by
  have eq : oddBit (residue q p) = check q (reduce p) := by
    rw [residue,odd_sub,odd_add,odd_add,pin]
    rfl
  rw [L,scalar,← eq,oddBit]
  by_cases h : residue q p % 2 = 0
  · simp [h]
  · have e : residue q p % 2 = 1 := by omega
    simp [e]

theorem gate_bounds (q : Gate P) (p : P → Bool) :
    -1 ≤ residue q (bit p) ∧ residue q (bit p) ≤ 3 := by
  have bits (x) : bit p x = 0 ∨ bit p x = 1 := by unfold bit; split <;> simp
  apply gate_range (bits q.x) (bits q.y) _ (bits q.out)
  cases q.z with
  | none => exact Or.inl rfl
  | some x => exact bits x

private theorem ends (p : P → Bool) (x : Option P) :
    atEnd (bit p) x = 0 ∨ atEnd (bit p) x = 1 := by
  cases x with
  | none => exact Or.inl rfl
  | some i => simp [atEnd,bit]

theorem diff_range (a : Site P) (f : Bool) (p : P → Bool) :
    diff a f 1 (bit p) = 0 ∨ Sign (diff a f 1 (bit p)) := by
  have hx := ends p a.x
  have hy := ends p a.y
  unfold Sign diff
  split <;> omega

/-- Both signs of the anchor give the same internal flip modulo two. -/
theorem site_parity (a : Site P) (f : Bool) (p : P → ℤ) {g : ℤ} (hg : Sign g) :
    oddBit (diff a f g p) = (label a (reduce p) ^^ f) := by
  have h : oddBit g = true := by rcases hg with rfl | rfl <;> decide
  cases f <;> simp [diff,odd_sub,odd_add,pin,label,h]

private theorem ternary {s t : I → ℤ} (ok : Signs s t) (i : I) :
    D s t i = 0 ∨ Sign (D s t i) := by
  obtain ⟨hs,ht⟩ := ok i
  unfold Sign at hs ht ⊢
  unfold D
  omega

/-- The indicator of a free site equals the linear site label plus
the complement of its internal flip. -/
theorem free_indicator (a : Site P) (f : Bool) (p : P → ℤ) {g : ℤ} (hg : Sign g)
    (ok : diff a f g p = 0 ∨ Sign (diff a f g p)) :
    X a (reduce p) + scalar (!f) = if diff a f g p = 0 then 1 else 0 := by
  have h := site_parity a f p hg
  unfold X
  generalize diff a f g p = d at *
  generalize label a (reduce p) = b at *
  rcases ok with rfl | rfl | rfl <;> cases b <;> cases f <;>
    simp [oddBit,scalar,binary] at h ⊢

def adjust (t : I → ℤ) (f offset : I → Bool) (i : I) :=
  if f i ^^ offset i then -t i else t i

private theorem report_bit {s t : ℤ} (hs : Sign s) (ht : Sign t) (f offset : Bool) :
    ((oddBit ((s-t)/2) ^^ f ^^ offset) = true ↔
      s ≠ if f ^^ offset then -t else t) := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
    cases f <;> cases offset <;> decide

/-- Correcting the second physical sign removes the internal flip and
applies the requested external offset. -/
theorem report_iff (a : I → Site P) (f offset w : I → Bool) (p : P → ℤ)
    {g : ℤ} (hg : Sign g) {s t : I → ℤ} (ok : Signs s t)
    (eq : ∀ i, D s t i = diff (a i) (f i) g p) :
    Encodes w s (adjust t f offset) ↔
      ∀ i, w i = (label (a i) (reduce p) ^^ offset i) := by
  have h (i) := report_bit (ok i).1 (ok i).2 (f i) (offset i)
  have he (i) : ((label (a i) (reduce p) ^^ offset i) = true ↔ s i ≠ adjust t f offset i) := by
    have e := h i
    change ((oddBit (D s t i) ^^ f i ^^ offset i) = true ↔ _) at e
    rw [eq,site_parity _ _ _ hg,Bool.xor_assoc _ (f i) (f i),Bool.xor_self,Bool.xor_false] at e
    exact e
  constructor
  · intro enc i
    exact Bool.eq_iff_iff.mpr ((enc i).2.2.trans (he i).symm)
  · intro hw i
    refine ⟨(ok i).1,?_,by rw [hw]; exact he i⟩
    have ht := (ok i).2
    unfold Sign at ht ⊢
    unfold adjust
    split <;> omega

def Binary (q : J → Gate P) (a : I → Site P) (offset w : I → Bool) :=
  ∃ p : P → Bool, (∀ j, check (q j) p = false) ∧
    ∀ i, w i = (label (a i) p ^^ offset i)

def Signed (q : J → Gate P) (a : I → Site P) (k : I) (F : J → Finset I)
    (f offset w : I → Bool) :=
  ∃ (p : P → ℤ) (s t : I → ℤ), Signs s t ∧
    (∀ i, D s t i = diff (a i) (f i) (s k) p) ∧
    Equations F (fun j => residue (q j) p) (s k) s t ∧ Encodes w s (adjust t f offset)

def effect (a : I → Site P) (F : J → Finset I) (j : J) :=
  ∑ i ∈ F j, X (a i)

private def eval (p : P → Bool) : ((P → Bool) → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  LinearMap.proj p

variable {q : J → Gate P} {a : I → Site P} {F : J → Finset I} {f : I → Bool}

private theorem model (p : P → ℤ) {g : ℤ} (hg : Sign g)
    (hd : ∀ i, diff (a i) (f i) g p = 0 ∨ Sign (diff (a i) (f i) g p))
    (flips : ∀ j, ∑ i ∈ F j, scalar (!(f i)) = 1) :
    Models (eval (reduce p)) (L ∘ q) (effect a F) F
      (fun j => residue (q j) p) (fun i => diff (a i) (f i) g p) :=
  of_offsets binary (X ∘ a) (fun i => scalar (!(f i)))
    (fun j => gate_parity (q j) p)
    (fun _ i _ => free_indicator (a i) (f i) p hg (hd i)) flips

variable [Fintype J]

/-- A fixed choice of groups and internal flips works for every word
and every external offset. The anchor has zero second endpoint. -/
theorem gates_iff (k : I) (anchor : (a k).y = none) (plain : f k = false)
    (unused : ∀ j, k ∉ F j)
    (apart : ∀ j l, j ≠ l → Disjoint (F j) (F l))
    (flips : ∀ j, ∑ i ∈ F j, scalar (!(f i)) = 1)
    (inside : ∀ j, effect a F j ∈ space (ZMod 2) (L ∘ q))
    (full : LinearIndependent (ZMod 2) (fun j => L (q j) + effect a F j))
    (offset w : I → Bool) :
    Binary q a offset w ↔ Signed q a k F f offset w := by
  constructor
  · rintro ⟨p,good,hw⟩
    let d := fun i => diff (a i) (f i) 1 (bit p)
    let r := fun j => residue (q j) (bit p)
    have hd (i) : d i = 0 ∨ Sign (d i) := diff_range _ _ _
    have pos : d k ≠ -1 := by
      have h := ends p (a k).x
      simp only [d,diff,plain,Bool.false_eq_true,if_false,anchor,show atEnd (bit p) none = 0 from rfl]
      omega
    have modl := model (q := q) (bit p) (Or.inl rfl : Sign 1) hd flips
    have hz (j) : eval (reduce (bit p)) ((L ∘ q) j) = 0 := by
      change L (q j) (reduce (bit p)) = 0
      rw [unbit,L,good]
      rfl
    have vanishes : space (ZMod 2) (L ∘ q) ≤ LinearMap.ker (eval (reduce (bit p))) :=
      Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact LinearMap.mem_ker.mpr (hz j))
    have even (j) : r j % 2 = 0 := by
      have h := hz j
      rw [modl.1 j] at h
      split at h
      · assumption
      · exact (one_ne_zero h).elim
    have odd (j) : ((ContactSlack.zeros (F j) d).card : ℤ) % 2 = 1 := by
      have h := LinearMap.mem_ker.mp (vanishes (inside j))
      rw [modl.2 j] at h
      split at h
      · assumption
      · exact (one_ne_zero h).elim
    obtain ⟨s,t,ok,hD,eq,ha⟩ := simultaneous F r apart hd (fun j => gate_bounds (q j) p) even odd
    have one := ha k (fun j hk => unused j (mem_filter.mp hk).1) pos
    refine ⟨bit p,s,t,ok,?_,?_,?_⟩
    · intro i
      rw [one,hD]
    · rw [one]
      exact eq
    · apply (report_iff a f offset w (bit p) (Or.inl rfl : Sign 1) ok (congrFun hD)).mpr
      rwa [unbit]
  · rintro ⟨p,s,t,ok,hD,eq,hw⟩
    have hg := (ok k).1
    have modl := model (q := q) (a := a) p hg
      (fun i => by rw [← hD i]; exact ternary ok i) flips
    have good := recover binary inside full modl ok (funext hD) hg eq
    exact ⟨reduce p, fun j => (scalar_zero _).mp (good j),
      (report_iff a f offset w p hg ok hD).mp hw⟩

/-- Supply one more disjoint dependency than gates. The groups and
flips are chosen before any word or affine offset is specified. -/
theorem compile (ind : LinearIndependent (ZMod 2) (L ∘ q))
    (C : Option J → Finset I) (nonempty : ∀ u, (C u).Nonempty)
    (separate : ∀ u v, u ≠ v → Disjoint (C u) (C v))
    (inside : ∀ u, (∑ i ∈ C u, X (a i)) ∈ space (ZMod 2) (L ∘ q))
    (k : I) (anchor : (a k).y = none) (unused : ∀ u, k ∉ C u) :
    ∃ (F : J → Finset I) (f : I → Bool), (∀ j l, j ≠ l → Disjoint (F j) (F l)) ∧
      (∀ j, k ∉ F j) ∧ f k = false ∧
      ∀ offset w, Binary q a offset w ↔ Signed q a k F f offset w := by
  classical
  obtain ⟨F,b,apart,used,bits,flips,sub,full⟩ := design ind (X ∘ a) C nonempty separate inside
  let f := fun i => if i = k then false else decide (b i = 0)
  have out (j) : k ∉ F j := by
    intro h
    obtain ⟨u,hu⟩ := used j k h
    exact unused u hu
  have plain : f k = false := if_pos rfl
  have odd (j) : ∑ i ∈ F j, scalar (!(f i)) = 1 := by
    rw [← flips j]
    apply sum_congr rfl
    intro i hi
    have ne : i ≠ k := ne_of_mem_of_not_mem hi (out j)
    rcases bits i with h | h <;> simp [f,ne,h,scalar]
  exact ⟨F,f,apart,out,plain,gates_iff k anchor plain out apart odd sub full⟩

assert_kernel_only TetraStereo.Combinatorics.ContactGates.gate_parity
assert_kernel_only TetraStereo.Combinatorics.ContactGates.gate_bounds
assert_kernel_only TetraStereo.Combinatorics.ContactGates.diff_range
assert_kernel_only TetraStereo.Combinatorics.ContactGates.site_parity
assert_kernel_only TetraStereo.Combinatorics.ContactGates.free_indicator
assert_kernel_only TetraStereo.Combinatorics.ContactGates.report_iff
assert_kernel_only TetraStereo.Combinatorics.ContactGates.gates_iff
assert_kernel_only TetraStereo.Combinatorics.ContactGates.compile

end TetraStereo.Combinatorics.ContactGates
