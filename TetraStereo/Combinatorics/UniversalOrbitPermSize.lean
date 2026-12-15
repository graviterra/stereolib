import TetraStereo.Combinatorics.UniversalOrbitPermFormula

/-!
# Closed sizes of the comparison formulas

Every distance contributes 48 nodes and every anchored determinant
120 nodes, counting the equality and conjunction. Negating each
right-hand coordinate adds two nodes per occurrence. The swap-word
arithmetic program pays its evaluation cost on exactly these same
occurrences. None of these formulas counts quantifier elimination.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit
open HexagonCage.Runtime Work UniversalStereo

variable {I : Type}

private def weight (k : ℕ) (e : Expr (XYZ I)) :=
  exprNodes e + (exprNodes e + (Join.varsE e).length * k) + 1

private theorem pairWeight (k : ℕ) (i j : I) :
    weight k (pairSquare i j) + 1 = 48 + 12*k := by
  change 23 + (23 + 12*k) + 1 + 1 = _
  omega

private theorem volumeWeight (k : ℕ) (a i j l : I) :
    weight k (anchoredVolume a i j l) + 1 = 120 + 30*k := by
  change 59 + (59 + 30*k) + 1 + 1 = _
  omega

private theorem sumRows {A B : Type} (xs : List A) (f : A → B) (g : B → ℕ) (n : ℕ)
    (h : ∀ x, g (f x) + 1 = n) :
    ((xs.map f).map (fun b => g b + 1)).sum = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,h,ih,List.length_cons,Nat.succ_mul,add_comm]

def alignmentSize (n : ℕ) (reflect : Bool) (k : ℕ) :=
  1 + n^2 * (48 + 12*k) + (if reflect then 0 else n^3 * (120 + 30*k))

private theorem product_size {A B : Type} (s : List A) (t : List B) :
    (s.product t).length = s.length * t.length := List.length_product s t

private theorem weighted (atoms : List I) (reflect : Bool) (k : ℕ) :
    cells (features atoms reflect) (weight k) = alignmentSize atoms.length reflect k := by
  cases reflect with
  | true =>
    change 1 + ((distances atoms).map _).sum = _
    unfold distances
    rw [sumRows _ _ _ _ (fun _ => pairWeight k ..)]
    simp [alignmentSize,product_size,pow_two]
  | false =>
    cases atoms with
    | nil => simp [alignmentSize,features,shape,cells,List.product]
    | cons a xs =>
      simp only [features,Bool.false_eq_true,if_false,cells,shape,List.map_append,List.sum_append]
      rw [sumRows _ _ _ _ (fun _ => pairWeight k ..),sumRows _ _ _ _ (fun _ => volumeWeight k ..)]
      simp only [alignmentSize,product_size,Bool.false_eq_true,if_false]
      ring

private def twisted (inv : Bool) (f : Formula (XYZ I ⊕ XYZ I)) :=
  if inv then Join.substF invertRight f else f

private theorem negNodes (e : Expr (XYZ I)) (π : Equiv.Perm I) :
    exprNodes (Join.substE invertRight (e.rename (fun k => .inr (π k.1,k.2)))) =
      exprNodes e + (Join.varsE e).length * 2 := by
  induction e with
  | var _ | rat _ => rfl
  | _ =>
    simp_all only [Expr.rename,Join.substE,exprNodes,Join.varsE,List.length_append,Nat.add_mul]
    omega

private theorem leftNodes (e : Expr (XYZ I)) :
    exprNodes (Join.substE invertRight (e.rename Sum.inl)) = exprNodes e := by
  induction e <;> simp_all only [Expr.rename,Join.substE,exprNodes]
  rfl

private theorem alignNodes (es : List (Expr (XYZ I))) (π : Equiv.Perm I) (inv : Bool) :
    formulaNodes (twisted inv (alignF es π)) = cells es (weight (if inv then 2 else 0)) := by
  induction es with
  | nil => cases inv <;> rfl
  | cons e es ih =>
    cases inv <;> simp only [twisted,alignF,Formula.all,List.foldr_cons,Bool.false_eq_true,
      if_true,if_false,Join.substF,formulaNodes,negNodes,leftNodes,exprNodes_rename,cells,
      List.map_cons,List.sum_cons,weight,Nat.mul_zero] at * <;> omega

variable (atoms : List I) (m : Marking I) (reflect : Bool)

private theorem disjunction (ps : List (Equiv.Perm I)) (inv : Bool) :
    formulaNodes (twisted inv (.any ps (alignF (features atoms reflect)))) =
      loop ps.length (alignmentSize atoms.length reflect (if inv then 2 else 0)) := by
  induction ps with
  | nil => cases inv <;> simp [twisted,Formula.any,Join.substF,formulaNodes,loop]
  | cons π ps ih =>
    have h := alignNodes (features atoms reflect) π inv
    rw [weighted] at h
    cases inv <;> simp only [twisted,Formula.any,List.foldr_cons,Bool.false_eq_true,
      if_true,if_false,Join.substF,formulaNodes,List.length_cons,loop,Nat.succ_mul] at * <;> omega

variable [DecidableEq I]

theorem compareF_nodes :
    formulaNodes (compareF atoms m reflect) =
      loop (perms atoms m).length (alignmentSize atoms.length reflect 0) :=
  disjunction atoms reflect (perms atoms m) false

theorem mirrorF_nodes :
    formulaNodes (mirrorF atoms m) =
      loop (perms atoms m).length (alignmentSize atoms.length false 2) :=
  disjunction atoms false (perms atoms m) true

theorem compareFM_closed :
    (compareFM atoms m reflect).steps =
      let n := atoms.length
      acceptedCost n + featuresCost n reflect + 1 +
        loop (perms atoms m).length (alignmentSize n reflect (applyCost n)) + 1 := by
  rw [compareFM_steps]
  simp only [compareCost,alignCost,← weighted]
  rfl

assert_kernel_only compareF_nodes
assert_kernel_only mirrorF_nodes
assert_kernel_only compareFM_closed

end TetraStereo.Combinatorics.Universal.Choice.Orbit
