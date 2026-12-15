import TetraStereo.Combinatorics.HexagonAlignment
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

/-!
# Four connected branches and a strict rational extension

Each branch has a distinguished root. Paths to the six joining edges
stay in their own color class, so the branches witnessing the minor
are disjoint. Other labels may be colored arbitrarily. No bound on
the number of sites or on the path lengths is assumed.
-/
namespace TetraStereo.Combinatorics.Universal.Hinge.Minor

abbrev Color := Fin 4

variable {I : Type} {G : I → I → Prop}

def adjacent (G : I → I → Prop) (x y : I) := G x y ∨ G y x

/-- The final parameter counts edges, with repetitions allowed. -/
inductive Walk (G : I → I → Prop) (color : I → Color) (x : I) : I → ℕ → Prop where
  | nil : Walk G color x x 0
  | step {y z : I} {n : ℕ} (path : Walk G color x y n) (edge : adjacent G y z)
      (same : color y = color z) : Walk G color x z (n+1)

theorem Walk.same {f : I → Color} {x y : I} {n : ℕ} (h : Walk G f x y n) : f x = f y := by
  induction h with
  | nil => rfl
  | step _ _ e ih => exact ih.trans e

structure K4 (G : I → I → Prop) where
  color : I → Color
  root : Color → I
  own : ∀ i, color (root i) = i
  bridge : ∀ i j, i ≠ j → ∃ x y n m, Walk G color (root i) x n ∧
    Walk G color (root j) y m ∧ adjacent G x y

def K4.Radius (M : K4 G) (B : ℕ) := ∀ i j, i ≠ j → ∃ x y n m,
  Walk G M.color (M.root i) x n ∧ Walk G M.color (M.root j) y m ∧
  adjacent G x y ∧ n ≤ B ∧ m ≤ B

theorem K4.radius (M : K4 G) : ∃ B, M.Radius B := by
  have e (i j : Color) : ∃ b : ℕ, i ≠ j → ∃ x y n m,
      Walk G M.color (M.root i) x n ∧ Walk G M.color (M.root j) y m ∧
      adjacent G x y ∧ n ≤ b ∧ m ≤ b := by
    by_cases h : i = j
    · exact ⟨0,fun ne => (ne h).elim⟩
    obtain ⟨x,y,n,m,a,b,c⟩ := M.bridge i j h
    exact ⟨n+m,fun _ => ⟨x,y,n,m,a,b,c,by omega,by omega⟩⟩
  choose f h using e
  refine ⟨∑ i, ∑ j, f i j,fun i j ne => ?_⟩
  have le : f i j ≤ ∑ a, ∑ b, f a b := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ b, f a b)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    exact Finset.single_le_sum (f := f i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  obtain ⟨x,y,n,m,a,b,c,d,g⟩ := h i j ne
  exact ⟨x,y,n,m,a,b,c,d.trans le,g.trans le⟩

/-- Positive off-diagonal distances and strict triangle inequalities on
every triple of distinct labels, including pairs outside the graph. -/
structure StrictTable (D : I → I → ℚ) : Prop where
  self : ∀ x, D x x = 0
  symm : ∀ x y, D x y = D y x
  pos : ∀ x y, x ≠ y → 0 < D x y
  triangle : ∀ x y z, x ≠ y → y ≠ z → x ≠ z → D x z < D x y + D y z

def cost (δ ε : ℚ) (i j : Color) :=
  if i = j then ε else if i.val % 2 = j.val % 2 then 2-δ else 1

def table [DecidableEq I] (f : I → Color) (δ ε : ℚ) (x y : I) :=
  if x = y then 0 else cost δ ε (f x) (f y)

variable {δ ε : ℚ}

theorem table_strict [DecidableEq I] (f : I → Color) (hd : 0 < δ)
    (he : 0 < ε) (le : ε ≤ δ) (small : δ ≤ 1) : StrictTable (table f δ ε) := by
  refine ⟨fun x => by simp [table],?_,?_,?_⟩
  · intro x y
    simp only [table,cost,eq_comm (a:=x) (b:=y),eq_comm (a:=f x) (b:=f y),
      eq_comm (a:=(f x).val % 2) (b:=(f y).val % 2)]
  · intro x y h
    rw [table,if_neg h]
    unfold cost
    split_ifs <;> linarith
  intro x y z h g k
  simp only [table,if_neg k,if_neg h,if_neg g]
  by_cases e : f x = f y
  · rw [e,show cost δ ε (f y) (f y) = ε by simp [cost]]
    linarith
  by_cases t : f y = f z
  · rw [t,show cost δ ε (f z) (f z) = ε by simp [cost]]
    linarith
  have lower (i j : Color) (ne : i ≠ j) : 1 ≤ cost δ ε i j := by
    rw [cost,if_neg ne]
    split <;> linarith
  have hi : cost δ ε (f x) (f z) < 2 := by
    unfold cost
    split_ifs <;> linarith
  linarith [lower _ _ e,lower _ _ t]

assert_kernel_only Walk.same
assert_kernel_only K4.radius
assert_kernel_only table_strict
end TetraStereo.Combinatorics.Universal.Hinge.Minor
