import TetraStereo.Combinatorics.UniversalBinaryPorts

/-!
# Fixed formulas for all seven measurement families
-/
namespace TetraStereo.Combinatorics.Universal.Binary
open UniversalStereo UniversalCarbon HexagonStrip

variable {I α : Type}

def reading (r : Port → Expr α) (v : I → Vec α) (k : Constraint I) : Formula α :=
  match k with
  | .bond i j _ | .nonbond i j _ => interval r true (sqExpr (minus (v i) (v j))) 1
  | .dot i x j _ => interval r false (innerExpr (minus (v i) (v x)) (minus (v j) (v x))) 1
  | .bend i x j _ =>
    let u := minus (v i) (v x)
    let w := minus (v j) (v x)
    let d := sqExpr u * sqExpr w
    let t := innerExpr u w
    .and (.lt 0 d) (.or
      (.and (.le 0 t) (interval r true (t*t) d))
      (.and (.lt t 0) (interval r true (-(t*t)) d)))
  | c => c.compile v

theorem reading_iff (r : Port → Expr α) (v : I → Vec α) (k : Constraint I)
    (ρ : α → ℝ) (bs : List Band) (h : Wired ρ r bs) :
    (reading r v k).Holds ρ ↔
      (write k (tight bs)).Holds (fun i => Vec.realize ρ (v i)) := by
  rw [← Constraint.compile_iff]
  cases k <;> simp only [reading,write,Constraint.compile,distanceTest,dotTest,bendTest,
    Formula.Holds,interval_iff ρ r bs h,if_true,Bool.false_eq_true,if_false]

def enabled (r : Port → Expr α) (v : I → Vec α) (k : Constraint I) : Formula α :=
  .or (.eq (r .active) 0) (reading r v k)

theorem enabled_iff (r : Port → Expr α) (v : I → Vec α) (k : Constraint I)
    (ρ : α → ℝ) (bs : List Band) (h : Wired ρ r bs) :
    (enabled r v k).Holds ρ ↔
      (bs ≠ [] → (write k (tight bs)).Holds (fun i => Vec.realize ρ (v i))) := by
  rw [enabled,Formula.Holds,Formula.Holds,h .active,reading_iff _ _ _ _ bs h]
  cases bs <;> simp [entry]

abbrev Pin (I : Type) := Constraint I × Port
abbrev Name (I : Type) := Coord I ⊕ Pin I

def wire (k : Constraint I) (t : Port) : Expr (Name I) := .var (.inr (k,t))
def atom (i : I) : Vec (Name I) := fun j => .var (.inl (i,j))

variable [DecidableEq I]

def data (cs : List (Constraint I)) (i : Pin I) := entry (buckets cs i.1) i.2

def frame (atoms : List I) (ks : List (Constraint I)) : Formula (Name I) :=
  .and (distinct atoms atom) (.all ks fun k => enabled (wire k) atom k)

theorem frame_iff (atoms : List I) (ks cs : List (Constraint I))
    (full : ∀ i, i ∈ atoms) (cover : ∀ c ∈ cs, key c ∈ ks)
    (ρ : Name I → ℝ) (input : ∀ i, ρ (.inr i) = (data cs i : ℝ)) :
    (frame atoms ks).Holds ρ ↔ Realizes cs (fun i => Vec.realize ρ (atom i)) := by
  have w (k : Constraint I) : Wired ρ (wire k) (buckets cs k) :=
    fun t => input (k,t)
  have d := tests_iff atoms [] atom ρ full
  simp only [tests,Formula.Holds,Formula.holds_all,Realizes,List.not_mem_nil,
    false_implies,implies_true,and_true] at d
  rw [frame,Formula.Holds,Formula.holds_all,d,Realizes,← buckets_iff cs _ ks cover]
  apply and_congr_right
  intro _
  exact forall_congr' fun k => forall_congr' fun _ => enabled_iff _ _ _ _ _ (w k)

assert_kernel_only reading_iff
assert_kernel_only frame_iff
end TetraStereo.Combinatorics.Universal.Binary
