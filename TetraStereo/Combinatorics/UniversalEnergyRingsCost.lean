import TetraStereo.Combinatorics.UniversalEnergyRings

/-!
# Exact preparation costs including all feature renamings

After removing the common spatial and potential terms, the remaining
work before the quantified query is cubic or linear in the atom-list
length. The query itself is retained with its own instance-specific
cost. No asymptotic bound on real elimination follows from this count.
-/

namespace TetraStereo.Combinatorics.Universal.Energy.Rings

open Work UniversalStereo

variable {I : Type}

theorem pair_nodes (i j : I) : exprNodes (pairSquare i j) = 23 := rfl

theorem volume_nodes (a i j k : I) : exprNodes (anchoredVolume a i j k) = 59 := rfl

private theorem nodes_map {α β : Type} (l : List β) (f : β → Expr α) (n : ℕ)
    (e : ∀ i, exprNodes (f i) = n) : featureNodes (l.map f) = l.length * n := by
  induction l with
  | nil => simp [featureNodes]
  | cons a l ih =>
    rw [List.map_cons,List.length_cons,Nat.succ_mul]
    unfold featureNodes at *
    rw [List.map_cons,List.sum_cons,e,ih,add_comm]

private theorem nodes_add {α : Type} (x y : List (Expr α)) :
    featureNodes (x ++ y) = featureNodes x + featureNodes y := by
  simp [featureNodes]

private theorem product_length {A B : Type} (s : List A) (t : List B) :
    (s.product t).length = s.length * t.length := List.length_product s t

variable (atoms : List I)

theorem full_nodes : featureNodes (shape atoms) = 23*atoms.length^2 + 59*atoms.length^3 := by
  cases atoms with
  | nil => rfl
  | cons a l =>
    simp only [shape,nodes_add]
    rw [nodes_map _ _ 23 (fun _ => pair_nodes ..),nodes_map _ _ 59 (fun _ => volume_nodes ..)]
    simp only [product_length]
    ring

theorem four_nodes (a b c : I) : featureNodes (shape4 atoms a b c) = 128*atoms.length := by
  induction atoms with
  | nil => rfl
  | cons i is ih =>
    change featureNodes ([pairSquare i a,pairSquare i b,pairSquare i c,anchoredVolume a b c i] ++
      shape4 is a b c) = _
    rw [nodes_add,ih,List.length_cons,Nat.mul_succ,add_comm]
    rfl

variable [DecidableEq I] (cs ts : List (Constraint I)) (p : Potential (UniversalStereo.Coord I))

def commonCost :=
  (stereoCompileM atoms cs).steps + (stereoCompileM atoms ts).steps +
  3 * (formulaNodes (UniversalStereo.compile atoms cs) + formulaNodes (UniversalStereo.compile atoms ts)
    + formulaNodes p.graph) + p.buildCost + 8 * p.size

def decisionCost (chart : Chart I) (q : Request) :=
  (problem (UniversalStereo.compile atoms cs) (UniversalStereo.compile atoms ts)
    p (entries atoms chart) q (UniversalStereo.coordinates atoms)).runCost

variable (q : Request)

theorem full_steps :
    (solveM atoms cs ts p none q).steps = commonCost atoms cs ts p +
      (184*atoms.length^3 + 78*atoms.length^2 + 30*atoms.length + 46) +
      decisionCost atoms cs ts p none q := by
  rw [solveM_steps]
  simp only [solveCost,commonCost,decisionCost,entriesCost,entries,totalCost,setupCost,
    full_nodes,length_shape,shapeCost,UniversalStereo.coordinates,product_length,List.length_finRange]
  ring

theorem four_steps (a b c : I) :
    (solveM atoms cs ts p (some (a,b,c)) q).steps = commonCost atoms cs ts p +
      (436*atoms.length + 42) + decisionCost atoms cs ts p (some (a,b,c)) q := by
  rw [solveM_steps]
  simp only [solveCost,commonCost,decisionCost,entriesCost,entries,totalCost,setupCost,
    four_nodes,length_shape4,shape4Cost,UniversalStereo.coordinates,product_length,List.length_finRange]
  ring

assert_kernel_only full_nodes
assert_kernel_only four_nodes
assert_kernel_only full_steps
assert_kernel_only four_steps

end TetraStereo.Combinatorics.Universal.Energy.Rings
