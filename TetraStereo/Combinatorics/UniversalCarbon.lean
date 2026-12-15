import TetraStereo.Combinatorics.UniversalCarbonArithmetic

/-!
# Exact carbon geometry for arbitrary finite labelled graphs

Compile the five fields of `HexagonCage.Model` for a finite list of sites,
a list of directed bonds and a list of determinant requests. The edge list
can be supplied directly or obtained from a decidable adjacency relation.
No graph cover, connectedness, symmetry, valence bound or cycle shape is
assumed. The formula reuses precisely the coordinates supplied by the caller.
-/

namespace TetraStereo.Combinatorics.UniversalCarbon

open HexagonStrip HexagonCage Universal

variable {I α : Type}

def edges (G : I → I → Prop) [DecidableRel G] (atoms : List I) : List (I × I) :=
  atoms.flatMap fun i => (atoms.filter fun j => decide (G i j)).map (fun j => (i,j))

theorem mem_edges (G : I → I → Prop) [DecidableRel G] (atoms : List I)
    (all : ∀ i, i ∈ atoms) (i j : I) :
    (i,j) ∈ edges G atoms ↔ G i j := by
  simp [edges,all]

def bonds (es : List (I × I)) (v : I → Vec α) : Formula α :=
  .all es fun e => .eq (sqExpr (minus (v e.1) (v e.2))) 1

def orient (hands : List (Hand I)) (v : I → Vec α) : Formula α :=
  .all hands fun h => .lt 0
    (detExpr (minus (v h.a) (v h.x)) (minus (v h.b) (v h.x)) (minus (v h.c) (v h.x)))

variable [DecidableEq I]

def distinct (atoms : List I) (v : I → Vec α) : Formula α :=
  .all atoms fun i => .all (atoms.filter fun j => decide (i ≠ j)) fun j =>
    .not (vecEq (v i) (v j))

def spans (es : List (I × I)) (v : I → Vec α) : Formula α :=
  .all es fun e => .all (es.filter fun f => decide (e.1 = f.1 ∧ e.2 ≠ f.2)) fun f =>
    .eq (sqExpr (minus (v e.2) (v f.2))) (.rat (8/3))

def clear (es : List (I × I)) (v : I → Vec α) : Formula α :=
  .all es fun e =>
    .all (es.filter fun f => decide (e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2)) fun f =>
      .not (crossing (minus (v e.2) (v e.1)) (minus (v f.2) (v f.1)) (minus (v f.1) (v e.1)))

def compileEdges (atoms : List I) (es : List (I × I)) (hands : List (Hand I))
    (v : I → Vec α) : Formula α :=
  .and (distinct atoms v) (.and (bonds es v) (.and (spans es v)
    (.and (clear es v) (orient hands v))))

def compile (G : I → I → Prop) [DecidableRel G] (atoms : List I)
    (hands : List (Hand I)) (v : I → Vec α) : Formula α :=
  compileEdges atoms (edges G atoms) hands v

private theorem clear_iff (G : I → I → Prop) (es : List (I × I)) (v : I → Vec α)
    (ρ : α → ℝ) (he : ∀ i j, (i,j) ∈ es ↔ G i j)
    (hb : ∀ i j, G i j → ‖Vec.realize ρ (v i) - Vec.realize ρ (v j)‖^2 = 1) :
    (clear es v).Holds ρ ↔ ∀ i j k l, G i j → G k l → Apart i j k l →
      ¬ meets (Vec.realize ρ (v j) - Vec.realize ρ (v i))
        (Vec.realize ρ (v l) - Vec.realize ρ (v k)) (Vec.realize ρ (v k) - Vec.realize ρ (v i)) := by
  have test (i j k l) (h : G i j) (h' : G k l) :
      (crossing (minus (v j) (v i)) (minus (v l) (v k)) (minus (v k) (v i))).Holds ρ ↔
      meets (Vec.realize ρ (v j) - Vec.realize ρ (v i))
        (Vec.realize ρ (v l) - Vec.realize ρ (v k)) (Vec.realize ρ (v k) - Vec.realize ρ (v i)) := by
    rw [crossing_iff,realize_minus,realize_minus,realize_minus]
    · rw [realize_minus,norm_sub_rev,hb i j h]
    · rw [realize_minus,norm_sub_rev,hb k l h']
  simp only [clear,Formula.holds_all,List.mem_filter,decide_eq_true_eq,Formula.Holds]
  constructor
  · intro h i j k l hij hkl ha
    exact (not_congr (test i j k l hij hkl)).mp
      (h (i,j) ((he i j).mpr hij) (k,l) ⟨(he k l).mpr hkl,ha⟩)
  rintro h ⟨i,j⟩ hij ⟨k,l⟩ ⟨hkl,ha⟩
  have a := (he i j).mp hij
  have b := (he k l).mp hkl
  exact (not_congr (test i j k l a b)).mpr (h i j k l a b ha)

/-- The edge list represents exactly the given adjacency relation.
Repeated atom labels, bonds and requests do not affect correctness. -/
theorem compileEdges_iff (G : I → I → Prop) (atoms : List I) (es : List (I × I))
    (hands : List (Hand I)) (v : I → Vec α) (ρ : α → ℝ) (all : ∀ i, i ∈ atoms)
    (he : ∀ i j, (i,j) ∈ es ↔ G i j) :
    (compileEdges atoms es hands v).Holds ρ ↔ Model G hands (fun i => Vec.realize ρ (v i)) := by
  have hi : (distinct atoms v).Holds ρ ↔ Function.Injective (fun i => Vec.realize ρ (v i)) := by
    simp only [distinct,Formula.holds_all,List.mem_filter,decide_eq_true_eq,Formula.Holds,
      vecEq_iff,all,true_and,true_implies]
    exact ⟨fun h i j hij => by_contra (fun hn => h i j hn hij), fun h i j hn => h.ne hn⟩
  have hb : (bonds es v).Holds ρ ↔
      ∀ i j, G i j → ‖Vec.realize ρ (v i) - Vec.realize ρ (v j)‖^2 = 1 := by
    simp [bonds,Prod.forall,he]
  have hs : (spans es v).Holds ρ ↔ ∀ i j k, G i j → G i k → j ≠ k →
      ‖Vec.realize ρ (v j) - Vec.realize ρ (v k)‖^2 = 8/3 := by
    simp only [spans,Formula.holds_all,List.mem_filter,decide_eq_true_eq,Formula.Holds,
      eval_sqExpr,realize_minus,Expr.eval]
    push_cast
    constructor
    · intro h i j k hij hik hjk
      exact h (i,j) ((he i j).mpr hij) (i,k) ⟨(he i k).mpr hik,rfl,hjk⟩
    rintro h ⟨i,j⟩ hij ⟨l,k⟩ ⟨hlk,e,hjk⟩
    change i = l at e
    subst l
    exact h i j k ((he i j).mp hij) ((he i k).mp hlk) hjk
  simp only [compileEdges,Formula.Holds,hi,hb,hs,orient,Formula.holds_all,
    eval_detExpr,realize_minus,Expr.eval_ofNat,Nat.cast_zero]
  constructor
  · rintro ⟨inj,b,s,a,o⟩
    exact ⟨inj,b,s,(clear_iff G es v ρ he b).mp a,o⟩
  intro m
  exact ⟨m.inj,m.bond,m.span,(clear_iff G es v ρ he m.bond).mpr m.clear,m.oriented⟩

theorem compile_iff (G : I → I → Prop) [DecidableRel G] (atoms : List I)
    (hands : List (Hand I)) (v : I → Vec α) (ρ : α → ℝ) (all : ∀ i, i ∈ atoms) :
    (compile G atoms hands v).Holds ρ ↔ Model G hands (fun i => Vec.realize ρ (v i)) :=
  compileEdges_iff G atoms _ hands v ρ all (mem_edges G atoms all)

assert_kernel_only compileEdges_iff
assert_kernel_only compile_iff

end TetraStereo.Combinatorics.UniversalCarbon
