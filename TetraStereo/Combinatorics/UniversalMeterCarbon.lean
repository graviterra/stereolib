import TetraStereo.Combinatorics.HexagonRuntimeWalk
import TetraStereo.Combinatorics.UniversalGraph

/-!
# Metered generation of the carbon formula

Count all list scans, including generation and copying of filtered
edge lists, projected minors and equality of three-component vectors.
A fixed arithmetic template constructs its bounded number of syntax
nodes using references to its inputs. No formula is evaluated here.
-/

namespace TetraStereo.Combinatorics.Universal.Work

open HexagonCage.Runtime
variable {α : Type}
open HexagonCage UniversalCarbon

variable {I A : Type}

def allListM (xs : List A) (f : A → Meter (Formula α)) : Meter (Formula α) :=
  ⟨Formula.all xs (fun x => (f x).out),cells xs (fun x => (f x).steps)⟩

def anyListM (xs : List A) (f : A → Meter (Formula α)) : Meter (Formula α) :=
  ⟨Formula.any xs (fun x => (f x).out),cells xs (fun x => (f x).steps)⟩

def vecEqM (u v : Vec α) :=
  allListM (List.finRange 3) fun i => unitOp (Formula.eq (u i) (v i))

def endpointM (u w : Vec α) :=
  let r := innerExpr u w
  (vecEqM (scale r u) w).localOp fun h => Formula.and (.le 0 r) (.and (.le r 1) h)

def cramerM (u v w : Vec α) (i j : Fin 3) :=
  let d := minorExpr u v i j
  let a := minorExpr w v i j
  let b := minorExpr w u i j
  (vecEqM (scale a u) (plus (scale d w) (scale b v))).localOp fun h =>
    Formula.and (.lt 0 d) (.and (.le 0 a) (.and (.le a d) (.and (.le 0 b) (.and (.le b d) h))))

def crossingM (u v w : Vec α) :=
  (endpointM u w).both ((endpointM u (plus w v)).both
    (anyListM (List.finRange 3) fun i => anyListM (List.finRange 3) fun j =>
      cramerM u v w i j) Formula.or) Formula.or

theorem crossingM_out (u v w : Vec α) : (crossingM u v w).out = crossing u v w := rfl

theorem crossingM_steps (u v w : Vec α) : (crossingM u v w).steps = 106 := by
  simp only [crossingM,endpointM,cramerM,vecEqM,Meter.both,Meter.localOp,
    allListM,anyListM,unitOp,cells_const]
  rfl

def pairListM (xs : List A) (keep : A → A → Bool) (f : A → A → Meter (Formula α)) :=
  allListM xs fun a => (select xs fun b => unitOp (keep a b)).next fun ys => allListM ys (f a)

def pairCost (n k : ℕ) := loop n (loop n 1 + loop n k + 1)

theorem pairListM_bound {xs : List A} {keep : A → A → Bool} {f : A → A → Meter (Formula α)}
    {n k : ℕ} (hn : xs.length ≤ n) (hk : ∀ a b, (f a b).steps ≤ k) :
    (pairListM xs keep f).steps ≤ pairCost n k := by
  apply cells_le hn
  intro a _
  simp only [select,Meter.next,unitOp,cells_const,allListM]
  exact Nat.add_le_add_right (Nat.add_le_add (loop_mono hn le_rfl)
    (cells_le ((List.length_filter_le _ _).trans hn) (fun b _ => hk a b))) _

variable (G : I → I → Prop) [DecidableRel G] (atoms : List I) (hands : List (Hand I))

def edgesM :=
  liftFlat (unitOp atoms) fun i => liftMap (adjM G atoms i) fun j => (i,j)

def edgeBudget (m : ℕ) := (start m).branch (start m).scan.scan

theorem edgesM_out : (edgesM G atoms).out = edges G atoms := rfl

theorem edgesM_fits : Fits (edgesM G atoms) (edgeBudget atoms.length) :=
  (fits_input atoms).flat (fun _ => ((fits_input atoms).filter _).map _)

variable [DecidableEq I]

def distinctM' :=
  pairListM atoms (fun i j => decide (i ≠ j)) (fun i j =>
    (vecEqM (siteVec i) (siteVec j)).localOp Formula.not)

def bondsM (es : List (I × I)) :=
  allListM es fun e =>
    unitOp (Formula.eq (sqExpr (minus (siteVec e.1) (siteVec e.2))) 1)

def spansM' (es : List (I × I)) :=
  pairListM es (fun e f => decide (e.1 = f.1 ∧ e.2 ≠ f.2)) (fun e f =>
    unitOp (Formula.eq (sqExpr (minus (siteVec e.2) (siteVec f.2))) (.rat (8/3))))

def clearM (es : List (I × I)) :=
  pairListM es (fun e f => decide (e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2))
    (fun e f =>
      (crossingM (minus (siteVec e.2) (siteVec e.1)) (minus (siteVec f.2) (siteVec f.1))
        (minus (siteVec f.1) (siteVec e.1))).localOp Formula.not)

def orientM :=
  allListM hands fun h => unitOp (Formula.lt 0
    (detExpr (minus (siteVec h.a) (siteVec h.x)) (minus (siteVec h.b) (siteVec h.x))
      (minus (siteVec h.c) (siteVec h.x))))

def carbonM :=
  (edgesM G atoms).next fun es =>
  (distinctM' atoms).both
    ((bondsM es).both
      ((spansM' es).both ((clearM es).both (orientM hands) Formula.and) Formula.and)
      Formula.and)
    Formula.and

theorem carbonM_out :
    (carbonM G atoms hands).out = UniversalCarbon.compile G atoms hands siteVec := rfl

def carbonCost (m h : ℕ) :=
  let E := edgeBudget m
  E.work + (pairCost m 8 + (loop E.size 1 + (pairCost E.size 1 +
    (pairCost E.size 107 + loop h 1 + 1) + 1) + 1) + 1) + 1

theorem carbonM_bound : (carbonM G atoms hands).steps ≤ carbonCost atoms.length hands.length := by
  have h := edgesM_fits G atoms
  simp only [carbonM,Meter.next,Meter.both,carbonCost]
  apply Nat.add_le_add_right
  apply Nat.add_le_add h.work
  apply Nat.add_le_add_right
  apply Nat.add_le_add
  · apply pairListM_bound le_rfl
    intro i j
    simp only [Meter.localOp,vecEqM,allListM,unitOp,cells_const]
    exact le_rfl
  apply Nat.add_le_add_right
  apply Nat.add_le_add
  · exact cells_le h.size (fun _ _ => le_rfl)
  apply Nat.add_le_add_right
  apply Nat.add_le_add
  · exact pairListM_bound h.size (fun _ _ => le_rfl)
  apply Nat.add_le_add_right
  apply Nat.add_le_add
  · apply pairListM_bound h.size
    intro i j
    simp only [Meter.localOp,crossingM_steps]
    exact le_rfl
  exact cells_le le_rfl (fun _ _ => le_rfl)

assert_kernel_only crossingM_out
assert_kernel_only crossingM_steps
assert_kernel_only edgesM_fits
assert_kernel_only carbonM_out
assert_kernel_only carbonM_bound

end TetraStereo.Combinatorics.Universal.Work
