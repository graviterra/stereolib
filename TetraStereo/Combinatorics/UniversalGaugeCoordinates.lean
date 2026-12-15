import TetraStereo.Combinatorics.UniversalGaugeMatrix
import TetraStereo.Combinatorics.UniversalGaugeRadical
import TetraStereo.Combinatorics.UniversalPathHydrogenCore

/-! # Rational frames, binary placements and arbitrary measured pairs

A label belongs to one site. The two positions can coincide for a fixed
label. The same bit is read twice when both endpoints have the same owner.
A frame may use any site-local binary operation, including a disjoint
collection of hydrogen exchanges. Only the two squared distances are
needed to order ordinary length errors.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Gauge
open Relation
variable {I A W : Type}

open HexagonStrip Atlas.Height

abbrev XYZ := Fin 3 → ℚ

noncomputable def space (p : XYZ) : V := !₂[(p 0:ℝ),(p 1:ℝ),(p 2:ℝ)]

def dist2 (p q : XYZ) : ℚ := (p 0-q 0)^2 + (p 1-q 1)^2 + (p 2-q 2)^2

theorem cast_dist2 (p q : XYZ) : (dist2 p q : ℝ) = ‖space p - space q‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  simp [space,dist2,Matrix.cons_val_two]

structure Frames (A I : Type) where
  owner : A → I
  ref : A → XYZ
  moving : A → Bool → XYZ

variable {n : ℕ} {F : Frames A (Fin n)} {ps : List (A × A)} {ε : ℝ}

def Frames.pose (f : Frames A I) (x : I → Bool) (a : A) := f.moving a (x (f.owner a))

def Frames.rows (f : Frames A I) (cost : ℚ → ℚ → W) (ps : List (A × A)) :=
  ps.map fun (a,b) => (⟨f.owner a,f.owner b,fun i j =>
    cost (dist2 (f.ref a) (f.ref b)) (dist2 (f.moving a i) (f.moving b j))⟩ : Reading I W)

def Agrees (f : Frames A I) (g : ℝ → ℝ) (ps : List (A × A)) (ε : ℝ) (x : I → Bool) :=
  ∀ p ∈ ps, |g ‖space (f.ref p.1) - space (f.ref p.2)‖ -
    g ‖space (f.pose x p.1) - space (f.pose x p.2)‖| ≤ ε

def Measures (val : W → ℝ) (cost : ℚ → ℚ → W) (g : ℝ → ℝ) :=
  ∀ a b c d, val (cost (dist2 a b) (dist2 c d)) =
    |g ‖space a - space b‖ - g ‖space c - space d‖|

theorem length_measure : Measures lengthVal Prod.mk id := by
  intro a b c d
  simp [lengthVal,cast_dist2,Real.sqrt_sq (norm_nonneg _)]

theorem square_measure : Measures (fun a : ℚ => (a : ℝ)) squaredGap (fun r => r^2) := by
  intro a b c d
  simp only [squaredGap_cast,cast_dist2,cast_dist2]

variable {val : W → ℝ} {o : Ops W} {g : ℝ → ℝ} {cost : ℚ → ℚ → W}

theorem rows_iff (m : Measures val cost g) (f : Frames A I) (ps : List (A × A))
    (ε : ℝ) (x : I → Bool) : Fits val (f.rows cost ps) ε x ↔ Agrees f g ps ε x := by
  unfold Fits Agrees
  unfold Measures at m
  simp only [Frames.rows,List.forall_mem_map,m,Frames.pose]

/-- Both the error value and an attaining mask use rational data only. -/
theorem run_xyz (h : Interprets o val) (m : Measures val cost g)
    (f : Frames A (Fin n)) (ps : List (A × A)) :
    let b := solve o (f.rows cost ps)
    (0 ≤ val b.1 ∧ Agrees f g ps (val b.1) (bits b.2)) ∧
    ∀ ε, val b.1 ≤ ε ↔ 0 ≤ ε ∧ ∃ x, Agrees f g ps ε x := by
  have sound := solve_fits h (f.rows cost ps)
  refine ⟨⟨sound.1,(rows_iff m _ _ _ _).mp sound.2⟩,fun ε => ?_⟩
  rw [solve_iff h]
  exact and_congr_right' (exists_congr (rows_iff m _ _ _))

open Path Path.Reach Path.Decorated

abbrev Group (n : ℕ) := Site (Fin n)

def hydrogens (p q : Group n → XYZ) : Frames (Group n) (Fin n) where
  owner := Prod.fst
  ref := p
  moving a b := q (exchange (fun _ => b) a)

theorem pose_exchange (p q : Group n → XYZ) (x : Fin n → Bool) :
    (hydrogens p q).pose x = q ∘ exchange x := by
  funext a
  rcases a with ⟨i,_|b⟩ <;> rfl

theorem zero_recovers {p q : Group n → XYZ} {E : Group n → Group n → Prop}
    {pairs : List (Group n × Group n)}
    (sym : ∀ i j, E i j → E j i) (dom : Dominates E (carbons _))
    (conn : ConnectedOn E (carbons _)) (rank : ∀ i, StarRank E (space ∘ p) (carbon i))
    (seen : ∀ i j, Near E 3 i j → (i,j) ∈ pairs ∨ (j,i) ∈ pairs)
    (zero : lengthVal (solve lengthOps ((hydrogens p q).rows Prod.mk pairs)).1 = 0) :
    table ((space ∘ p) ∘ carbon) = table ((space ∘ q) ∘ carbon) := by
  have ok := (run_xyz length_interprets length_measure (hydrogens p q) pairs).1.2
  rw [zero] at ok
  let x := bits (solve lengthOps ((hydrogens p q).rows Prod.mk pairs)).2
  have read (i j : Group n) (e : (i,j) ∈ pairs) :
      Same (space ∘ p) ((space ∘ q) ∘ exchange x) i j := by
    have z := ok (i,j) e
    rw [pose_exchange] at z
    exact congrArg (fun t : ℝ => t^2) (sub_eq_zero.mp
      (abs_eq_zero.mp (le_antisymm z (abs_nonneg _))))
  apply global_table (b := x) sym dom conn rank
  intro i j near
  exact (seen _ _ near).elim (read i j) (fun e => same_sym _ _ _ _ (read j i e))

assert_kernel_only cast_dist2
assert_kernel_only length_measure
assert_kernel_only square_measure
assert_kernel_only rows_iff
assert_kernel_only run_xyz
assert_kernel_only pose_exchange
assert_kernel_only zero_recovers

end TetraStereo.Combinatorics.UniversalStereo.Gauge
