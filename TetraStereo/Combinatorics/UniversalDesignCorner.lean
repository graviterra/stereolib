import TetraStereo.Combinatorics.UniversalDesignAlternation
import TetraStereo.Combinatorics.UniversalDesignTolerance

/-!
# A saturated face of a tolerance box reads the exact chosen design

All lengths vary independently. The two copies of each first-block
variable are forced to have equal centers. Saturation exposes that value
without access to it in the predicate on manufactured lengths.
-/
noncomputable section
namespace TetraStereo.Combinatorics.Universal.Design.Corner
open Alternation Tolerance

abbrev Pins (I J : Type) := I ⊕ I ⊕ J
variable {I J Z : Type}

def pack (a b : I → ℝ) (s : J → ℝ) : Pins I J → ℝ := Sum.elim a (Sum.elim b s)
def A (u : Pins I J → ℝ) (i : I) := u (.inl i)
def B (u : Pins I J → ℝ) (i : I) := u (.inr (.inl i))
def S (u : Pins I J → ℝ) (j : J) := u (.inr (.inr j))

def twin (a b : ℝ) :=
  1 < a ∧ a < 2 ∧ 1 < b ∧ b < 2 ∧ a-b ≤ 1/2 ∧ b-a ≤ 1/2
def middle (s : ℝ) := 5/4 < s ∧ s < 7/4
def allowed (u : Pins I J → ℝ) :=
  (∀ i, twin (A u i) (B u i)) ∧ ∀ j, 5/4 ≤ S u j ∧ S u j ≤ 7/4
def active (u : Pins I J → ℝ) :=
  (∀ i, A u i - B u i = 1/2) ∧ ∀ j, middle (S u j)

variable (φ : (I → ℝ) → (J → ℝ) → Z → Prop)

def accepts (u : Pins I J → ℝ) :=
  allowed u ∧ (active u → ∃ x y, (∀ i, chart (A u i + B u i - 3/2) (x i)) ∧
    (∀ j, chart (2*S u j - 3/2) (y j)) ∧ ∃ z, φ x y z)

def Solves (r : ℝ) := ∃ c, Works (accepts φ) c r

theorem encode (x : ℝ) : ∃ s, middle s ∧ chart (2*s - 3/2) x := by
  obtain ⟨r,h⟩ := represents x
  refine ⟨(r+3/2)/2,?_,by rwa [show 2*((r+3/2)/2)-3/2 = r by ring]⟩
  unfold chart at h
  constructor <;> linarith

theorem decode {s : ℝ} (h : middle s) : ∃ x, chart (2*s - 3/2) x := by
  let r := 2*s-3/2
  have a : 1 < r := by unfold r; linarith [h.1]
  have b : r < 2 := by unfold r; linarith [h.2]
  refine ⟨(2*r-3)/((r-1)*(2-r)),a,b,?_⟩
  rw [mul_assoc,div_mul_cancel₀ _ (mul_pos (sub_pos.mpr a) (sub_pos.mpr b)).ne']

theorem extreme {c : Pins I J → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : Works (accepts φ) c r) :
    (∀ i, twin (A c i + r) (B c i - r) ∧ twin (A c i - r) (B c i + r)) ∧
    ∀ j, 5/4 ≤ S c j - r ∧ S c j + r ≤ 7/4 := by
  have hi := (h (pack (fun i => A c i + r) (fun i => B c i - r) (fun j => S c j + r))
    (by rintro (i|i|j) <;> simp [pack,A,B,S,abs_le] <;> linarith)).1
  have lo := (h (pack (fun i => A c i - r) (fun i => B c i + r) (fun j => S c j - r))
    (by rintro (i|i|j) <;> simp [pack,A,B,S,abs_le] <;> linarith)).1
  exact ⟨fun i => ⟨hi.1 i,lo.1 i⟩,fun j => ⟨(lo.2 j).1,(hi.2 j).2⟩⟩

theorem forward (ok : ∃ x, ∀ y, ∃ z, φ x y z) : Solves φ (1/4) := by
  obtain ⟨x,hx⟩ := ok
  choose a ha ea using fun i => encode (x i)
  refine ⟨pack a a (fun _ => 3/2),fun u e => ?_⟩
  have pa (i : I) : |A u i - a i| ≤ 1/4 := e (.inl i)
  have pb (i : I) : |B u i - a i| ≤ 1/4 := e (.inr (.inl i))
  refine ⟨⟨fun i => ?_,fun j => ?_⟩,fun act => ?_⟩
  · have w := ha i
    unfold middle at w
    have f := abs_le.mp (pa i)
    have g := abs_le.mp (pb i)
    unfold twin
    repeat' first | constructor | linarith
  · have g : |S u j - 3/2| ≤ 1/4 := e (.inr (.inr j))
    constructor <;> linarith [abs_le.mp g]
  choose y hy using fun j => decode (act.2 j)
  refine ⟨x,y,fun i => ?_,hy,hx y⟩
  have eq : A u i + B u i - 3/2 = 2*a i - 3/2 := by
    linarith [abs_le.mp (pa i),abs_le.mp (pb i),act.1 i]
  exact eq.symm ▸ ea i

theorem backward (ok : Solves φ (1/4)) : ∃ x, ∀ y, ∃ z, φ x y z := by
  obtain ⟨c,h⟩ := ok
  obtain ⟨f,g⟩ := extreme φ (by norm_num) h
  have pairs (i : I) : A c i = B c i ∧ middle (A c i) := by
    have a := f i
    unfold twin at a
    exact ⟨by linarith,by constructor <;> linarith⟩
  choose x hx using fun i => decode (pairs i).2
  refine ⟨x,fun y => ?_⟩
  choose s hs es using fun j => encode (y j)
  let u := pack (fun i => A c i + 1/4) (fun i => B c i - 1/4) s
  have near : ∀ i, |u i - c i| ≤ 1/4 := by
    rintro (i|i|j)
    · simp [u,pack,A]
    · simp [u,pack,B]
    change |s j - S c j| ≤ 1/4
    rw [abs_le]
    constructor <;> linarith [(hs j).1,(hs j).2,g j]
  have act : active u := by
    refine ⟨fun i => ?_,hs⟩
    change A c i + 1/4 - (B c i - 1/4) = 1/2
    linarith [(pairs i).1]
  obtain ⟨v,w,hv,hw,z,hz⟩ := (h u near).2 act
  have ev : v = x := by
    funext i
    have eq : A u i + B u i - 3/2 = 2*A c i - 3/2 := by
      change A c i + 1/4 + (B c i - 1/4) - 3/2 = _
      linarith [(pairs i).1]
    exact same (eq ▸ hv i) (hx i)
  have ew : w = y := funext fun j => same (hw j) (es j)
  exact ⟨z,ev ▸ ew ▸ hz⟩

theorem sharp : Solves φ (1/4) ↔ ∃ x, ∀ y, ∃ z, φ x y z :=
  ⟨backward φ,forward φ⟩

theorem below [Nonempty I] {r : ℝ} (hr : r < 1/4) : Solves φ r := by
  refine ⟨fun _ => 3/2,fun u e => ⟨⟨fun i => ?_,fun j => ?_⟩,fun act => ?_⟩⟩
  · have a := abs_le.mp (e (.inl i))
    have b := abs_le.mp (e (.inr (.inl i)))
    unfold twin A B
    repeat' first | constructor | linarith
  · unfold S
    constructor <;> linarith [abs_le.mp (e (.inr (.inr j)))]
  obtain ⟨i⟩ := ‹Nonempty I›
  have eq := act.1 i
  unfold A B at eq
  exfalso
  linarith [abs_le.mp (e (.inl i)),abs_le.mp (e (.inr (.inl i)))]

theorem above [Nonempty J] {r : ℝ} (hr : 1/4 < r) : ¬ Solves φ r := by
  rintro ⟨c,h⟩
  obtain ⟨j⟩ := ‹Nonempty J›
  linarith [(extreme φ (by linarith) h).2 j]

assert_kernel_only encode
assert_kernel_only decode
assert_kernel_only extreme
assert_kernel_only forward
assert_kernel_only backward
assert_kernel_only sharp
assert_kernel_only below
assert_kernel_only above
end TetraStereo.Combinatorics.Universal.Design.Corner
