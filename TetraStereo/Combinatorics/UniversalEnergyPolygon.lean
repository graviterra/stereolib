import TetraStereo.Combinatorics.UniversalEnergyChain
import TetraStereo.Combinatorics.UniversalEnergyFence
import TetraStereo.Combinatorics.UniversalJoin

/-!
# Decision for any fixed number of straight links

Vertices are real, even when the input endpoints are rational. The
universal scalar ranges over the entire link. Auxiliary variables can
change at every point, after the choice of the interpolation parameter.
-/
namespace TetraStereo.Combinatorics.Universal.Energy
open Set Quantified

variable {α β : Type}

def imageSet (g : Formula (α ⊕ β)) : Set (α → ℝ) :=
  {z | ∃ w, g.Holds (Sum.elim z w)}

abbrev Knot (α : Type) (n : ℕ) := Fin (n+1) × α
abbrev Link (α : Type) (n : ℕ) := Unit ⊕ Knot α n

variable {n : ℕ}
def knot (k : Fin (n+1)) (i : α) : Expr (Link α n) := .var (.inr (k,i))
def timeVar : Expr (Link α n) := .var (.inl ())
def along (j : Fin n) (i : α) : Expr (Link α n) :=
  (1-timeVar) * knot j.castSucc i + timeVar * knot j.succ i

def endpoint (xs : List α) (k : Fin (n+1)) (x : α → ℚ) : Formula (Link α n) :=
  .all xs fun i => .eq (knot k i) (.rat (x i))

def vertices (v : Knot α n → ℝ) (k : Fin (n+1)) (i : α) := v (k,i)

theorem endpoint_iff (xs : List α) (full : ∀ i, i ∈ xs) (k : Fin (n+1))
    (x : α → ℚ) (t : Unit → ℝ) (v : Knot α n → ℝ) :
    (endpoint xs k x).Holds (Sum.elim t v) ↔ vertices v k = realPoint x := by
  simp [endpoint,knot,full,vertices,realPoint,funext_iff]

variable [DecidableEq α] [DecidableEq β] (g : Formula (α ⊕ β)) (ys : List β)

def projected (n : ℕ) : Formula (Link α n) :=
  (exList (ys.map Sum.inr) (.atom g)).compile.rename
    (Sum.elim (fun i => .inr (0,i)) (fun _ => .inl ()))

def atPoint (pt : α → Expr (Link α n)) : Formula (Link α n) :=
  Join.substF (Sum.elim (fun _ => 0) (fun k => pt k.2)) (projected g ys n)

theorem atPoint_iff (fy : ∀ j, j ∈ ys) (pt : α → Expr (Link α n)) (ρ : Link α n → ℝ) :
    (atPoint g ys pt).Holds ρ ↔ (fun i => (pt i).eval ρ) ∈ imageSet g := by
  rw [atPoint,Join.holds_substF,projected,Formula.holds_rename,compile_iff,exists_right _ fy]
  rfl

def pathBody (xs : List α) (x y : α → ℚ) (n : ℕ) : Formula (Link α n) :=
  .and (endpoint xs 0 x) (.and (endpoint xs (Fin.last n) y)
    (.and (atPoint g ys (knot 0)) (((.le 0 timeVar : Formula (Link α n)).and
      (.le timeVar 1)).imp (.all (List.finRange n) fun j => atPoint g ys (along j)))))

theorem body_iff [Fintype α] (fy : ∀ j, j ∈ ys) (xs : List α) (full : ∀ i, i ∈ xs)
    (x y : α → ℚ) (v : Knot α n → ℝ) :
    (∀ t : Unit → ℝ, (pathBody g ys xs x y n).Holds (Sum.elim t v)) ↔
      Chain (imageSet g) (realPoint x) (realPoint y) n (vertices v) := by
  have main (t : Unit → ℝ) :
      (pathBody g ys xs x y n).Holds (Sum.elim t v) ↔
      vertices v 0 = realPoint x ∧ vertices v (Fin.last n) = realPoint y ∧
      vertices v 0 ∈ imageSet g ∧ (t () ∈ Icc (0:ℝ) 1 →
        ∀ j : Fin n, (1-t ()) • vertices v j.castSucc + t () • vertices v j.succ ∈ imageSet g) := by
    simp only [pathBody,Formula.Holds,endpoint_iff xs full,Formula.holds_imp,
      Formula.holds_all,List.mem_finRange,true_implies,atPoint_iff g ys fy,
      along,knot,timeVar,Expr.eval,Nat.cast_zero,Nat.cast_one,Rat.cast_zero,Rat.cast_one]
    rfl
  simp only [main]
  constructor
  · intro h
    obtain ⟨h₀,hn,hx,_⟩ := h (fun _ => 0)
    refine ⟨h₀,hn,h₀ ▸ hx,?_⟩
    intro j
    rw [segment_eq_image]
    rintro _ ⟨t,ht,rfl⟩
    exact (h (fun _ => t)).2.2.2 ht j
  rintro ⟨h₀,hn,hx,hs⟩ t
  refine ⟨h₀,hn,h₀.symm ▸ hx,?_⟩
  intro ht j
  apply hs
  rw [segment_eq_image]
  exact ⟨t (),ht,rfl⟩

def pathQuery (xs : List α) (x y : α → ℚ) (n : ℕ) : Quantified (Link α n) :=
  exList (((List.finRange (n+1)).product xs).map Sum.inr)
    (allList ([()].map Sum.inl) (.atom (pathBody g ys xs x y n)))

theorem pathQuery_iff [Fintype α] (fy : ∀ j, j ∈ ys) (xs : List α) (full : ∀ i, i ∈ xs)
    (x y : α → ℚ) (n : ℕ) :
    (pathQuery g ys xs x y n).run = true ↔
      ∃ v, Chain (imageSet g) (realPoint x) (realPoint y) n v := by
  have hk : ∀ k : Knot α n, k ∈ (List.finRange (n+1)).product xs :=
    fun k => List.mem_product.mpr ⟨List.mem_finRange _,full _⟩
  rw [pathQuery,Quantified.run_iff,exists_right _ hk]
  simp only [forall_left [()] (by simp),Holds,body_iff g ys fy xs full]
  exact ⟨fun ⟨v,h⟩ => ⟨_,h⟩,fun ⟨v,h⟩ => ⟨fun k => v k.1 k.2,h⟩⟩

assert_kernel_only atPoint_iff
assert_kernel_only pathQuery_iff
end TetraStereo.Combinatorics.Universal.Energy
