import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TetraStereo.KernelOnly

/-! # Thirteen ternary points in eight coordinates

The kernel of the two displayed normals is spanned by six ternary
columns. Its ternary points are zero and the columns up to sign.
They have even sum, while the half-sum of the columns is integral
and has sum five.
-/

namespace TetraStereo.Combinatorics.ContactEight

abbrev Vector8 := Fin 8 → ℤ

def U {R : Type*} [CommRing R] (x : Fin 8 → R) : Prop :=
  x 0 - x 1 - 3*x 2 - 3*x 4 - x 5 - x 6 = 0 ∧
  7*x 0 + 5*x 1 - 8*x 2 + 9*x 3 + 2*x 4 - 2*x 5 - 13*x 7 = 0

def column : Fin 6 → Vector8 :=
  ![![1,-1,0,0,0,1,1,0],
    ![1,-1,0,1,1,0,-1,1],
    ![1,-1,1,-1,0,-1,0,-1],
    ![1,1,-1,-1,1,0,0,1],
    ![1,1,1,0,-1,1,-1,0],
    ![1,1,1,1,-1,-1,1,1]]

def Ternary (x : Vector8) := ∀ i, -1 ≤ x i ∧ x i ≤ 1

abbrev Label := Option (Fin 6 × Bool)

def point : Label → Vector8
  | none => fun _ => 0
  | some (i,false) => column i
  | some (i,true) => fun j => -column i j

theorem valid : ∀ j, U (point j) ∧ Ternary (point j) := by
  unfold U Ternary
  decide +kernel

private def front (x : Vector8) := [x 0,x 1,x 2,x 3,x 4,x 5]

private theorem distinct : ∀ i j, front (point i) = front (point j) → i = j := by
  decide +kernel

private theorem determined {x y : Vector8} (hx : U x) (hy : U y) (eq : front x = front y) :
    x = y := by
  simp only [front,List.cons.injEq,and_true] at eq
  obtain ⟨a,b,c,d,e,f⟩ := eq
  unfold U at hx hy
  funext i
  fin_cases i
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e
  · exact f
  · exact (show x 6 = y 6 by omega)
  · exact (show x 7 = y 7 by omega)

private def feasible (a b c d e f : ℤ) : Prop :=
  -1 ≤ a - b - 3*c - 3*e - f ∧ a - b - 3*c - 3*e - f ≤ 1 ∧
  (7*a + 5*b - 8*c + 9*d + 2*e - 2*f = -13 ∨
   7*a + 5*b - 8*c + 9*d + 2*e - 2*f = 0 ∨
   7*a + 5*b - 8*c + 9*d + 2*e - 2*f = 13)

private theorem test {x : Vector8} (hx : U x) (ht : Ternary x) :
    feasible (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  have := ht 6
  have := ht 7
  unfold U at hx
  unfold feasible
  omega

private def trit (a : Fin 3) : ℤ := a.val - (1 : ℤ)

private theorem encode {x : ℤ} (h : -1 ≤ x ∧ x ≤ 1) : ∃ a, x = trit a := by
  refine ⟨⟨(x+1).toNat,by omega⟩,?_⟩
  unfold trit
  simp
  omega

/-- Only 3^6 prefixes need checking. -/
private theorem table : ∀ a b c d e f : Fin 3,
    feasible (trit a) (trit b) (trit c) (trit d) (trit e) (trit f) →
    ∃ j, [trit a,trit b,trit c,trit d,trit e,trit f] = front (point j) := by
  unfold feasible
  decide +kernel

theorem classified {x : Vector8} (hx : U x) (ht : Ternary x) : ∃ j, x = point j := by
  obtain ⟨a,ha⟩ := encode (ht 0)
  obtain ⟨b,hb⟩ := encode (ht 1)
  obtain ⟨c,hc⟩ := encode (ht 2)
  obtain ⟨d,hd⟩ := encode (ht 3)
  obtain ⟨e,he⟩ := encode (ht 4)
  obtain ⟨f,hf⟩ := encode (ht 5)
  have ok := test hx ht
  rw [ha,hb,hc,hd,he,hf] at ok
  obtain ⟨j,hj⟩ := table a b c d e f ok
  refine ⟨j,determined hx (valid j).1 ?_⟩
  rw [front,ha,hb,hc,hd,he,hf,hj]

theorem ternary_iff (x : Vector8) : U x ∧ Ternary x ↔ ∃! j, x = point j := by
  constructor
  · rintro ⟨hx,ht⟩
    obtain ⟨j,rfl⟩ := classified hx ht
    exact ⟨j,rfl,fun i eq => distinct i j (congrArg front eq.symm)⟩
  · rintro ⟨j,rfl,_⟩
    exact valid j

theorem label_count : Fintype.card Label = 13 := by simp [Label]

theorem ternary_even {x : Vector8} (hx : U x) (ht : Ternary x) : (∑ i, x i) % 2 = 0 := by
  obtain ⟨j,rfl⟩ := classified hx ht
  exact (show ∀ k, (∑ i, point k i) % 2 = 0 by decide +kernel) j

def witness : Vector8 := ![3,0,1,0,0,0,0,1]

theorem witness_valid : U witness ∧ ∑ i, witness i = 5 := by
  unfold U
  decide +kernel

theorem witness_twice : ∀ i, ∑ j, column j i = 2 * witness i := by decide +kernel

noncomputable section

def combination (c : Fin 6 → ℝ) (i : Fin 8) : ℝ := ∑ j, c j * (column j i : ℝ)

/-- A left inverse using the six coordinates other than 5 and 6. -/
def coefficients (x : Fin 8 → ℝ) : Fin 6 → ℝ :=
  ![(x 0 - x 1 - 2*x 2 - 2*x 4)/2,
    (x 0 + x 1 + 2*x 3 + 2*x 4 - 2*x 7)/2,
    (-x 0 - x 1 + 2*x 2 - 2*x 3 + 2*x 7)/2,
    (-x 3 + x 7)/2,
    (3*x 0 + 3*x 1 - 2*x 2 + 4*x 3 + 2*x 4 - 6*x 7)/2,
    (-2*x 0 - 2*x 1 + 2*x 2 - 3*x 3 - 2*x 4 + 5*x 7)/2]

private theorem vector6 {R : Type*} (a b c d e f : R) :
    ![a,b,c,d,e,f] 2 = c ∧ ![a,b,c,d,e,f] 3 = d ∧
    ![a,b,c,d,e,f] 4 = e ∧ ![a,b,c,d,e,f] 5 = f := ⟨rfl,rfl,rfl,rfl⟩

private theorem vector8 {R : Type*} (a b c d e f g h : R) :
    ![a,b,c,d,e,f,g,h] 2 = c ∧ ![a,b,c,d,e,f,g,h] 3 = d ∧
    ![a,b,c,d,e,f,g,h] 4 = e ∧ ![a,b,c,d,e,f,g,h] 5 = f ∧
    ![a,b,c,d,e,f,g,h] 6 = g ∧ ![a,b,c,d,e,f,g,h] 7 = h := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem recover (c : Fin 6 → ℝ) : coefficients (combination c) = c := by
  funext i
  fin_cases i <;> norm_num [coefficients,combination,column,Fin.sum_univ_succ,vector8] <;> ring!

theorem reconstruct {x : Fin 8 → ℝ} (hx : U x) : combination (coefficients x) = x := by
  obtain ⟨a,b⟩ := hx
  funext i
  fin_cases i <;> norm_num [combination,coefficients,column,Fin.sum_univ_succ,vector6] <;> linarith!

/-- The six displayed ternary columns form a basis of the real kernel. -/
theorem span_iff (x : Fin 8 → ℝ) : U x ↔ ∃! c, combination c = x := by
  constructor
  · intro hx
    refine ⟨coefficients x,reconstruct hx,?_⟩
    intro c eq
    rw [← eq,recover]
  · rintro ⟨c,rfl,_⟩
    unfold U
    constructor <;> norm_num [combination,column,Fin.sum_univ_succ,vector8] <;> ring

end

assert_kernel_only TetraStereo.Combinatorics.ContactEight.valid
assert_kernel_only TetraStereo.Combinatorics.ContactEight.classified
assert_kernel_only TetraStereo.Combinatorics.ContactEight.ternary_iff
assert_kernel_only TetraStereo.Combinatorics.ContactEight.label_count
assert_kernel_only TetraStereo.Combinatorics.ContactEight.ternary_even
assert_kernel_only TetraStereo.Combinatorics.ContactEight.witness_valid
assert_kernel_only TetraStereo.Combinatorics.ContactEight.witness_twice
assert_kernel_only TetraStereo.Combinatorics.ContactEight.recover
assert_kernel_only TetraStereo.Combinatorics.ContactEight.reconstruct
assert_kernel_only TetraStereo.Combinatorics.ContactEight.span_iff

end TetraStereo.Combinatorics.ContactEight
