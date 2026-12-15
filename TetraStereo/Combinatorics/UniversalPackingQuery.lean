import TetraStereo.Combinatorics.UniversalPackingSyntax

/-!
# Footprints of local observations

Only the Cartesian coordinates of named bridges need local quantifiers.
The public variables are three scalars per anchor plus one per bridge.
-/
namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip
open UniversalStereo UniversalCarbon
variable {J B : Type}

abbrev Site (J B : Type) := J ⊕ B
abbrev Name (J B : Type) := (Coord J ⊕ B) ⊕ Coord B

def point : Site J B → Vec (Name J B)
  | .inl i => fun k => .var (.inl (.inl (i,k)))
  | .inr x => fun k => .var (.inr (x,k))

noncomputable def loc (ρ : Name J B → ℝ) (i : Site J B) : V := Vec.realize ρ (point i)
noncomputable def anchor (ρ : Name J B → ℝ) (i : J) := loc ρ (.inl i)
def tag (ρ : Name J B → ℝ) (x : B) := ρ (.inl (.inr x))

inductive Query (J B : Type) where
  | live (x : B)
  | apart (a b : Site J B)
  | ask (c : Constraint (Site J B))

def Query.sites : Query J B → List (Site J B)
  | .live x => [.inr x]
  | .apart i j | .ask (.bond i j _) | .ask (.nonbond i j _) => [i,j]
  | .ask (.dot i x j _) | .ask (.bend i x j _) => [i,x,j]
  | .ask (.hand a b c d _) | .ask (.alkene a b c d _) | .ask (.disjoint a b c d) => [a,b,c,d]

def Query.refs (q : Query J B) := q.sites.filterMap Sum.getRight?

theorem Query.mem (q : Query J B) (x : B) : x ∈ q.refs ↔ Sum.inr x ∈ q.sites := by
  rw [refs,List.mem_filterMap]
  constructor
  · rintro ⟨i,h,g⟩
    cases i <;> simp_all
  exact fun h => ⟨.inr x,h,rfl⟩

theorem Query.size (q : Query J B) : q.refs.length ≤ 4 := by
  apply le_trans (List.length_filterMap_le Sum.getRight? q.sites)
  cases q with
  | ask c => cases c <;> simp [sites]
  | _ => simp [sites]

def Query.Holds (p : Site J B → V) : Query J B → Prop
  | .live _ => True
  | .apart i j => p i ≠ p j
  | .ask c => c.Holds p

theorem Query.locality {q : Query J B} {p r : Site J B → V}
    (h : ∀ i ∈ q.sites, p i = r i) : q.Holds p ↔ q.Holds r := by
  cases q with
  | ask c => cases c <;> simp [sites] at h <;> simp_all [Holds,Constraint.Holds]
  | _ => simp [sites] at h; simp_all [Holds]

def Query.test : Query J B → Formula (Name J B)
  | .live _ => .top
  | .apart i j => .not (vecEq (point i) (point j))
  | .ask c => c.compile point

theorem Query.test_iff (q : Query J B) (ρ : Name J B → ℝ) :
    q.test.Holds ρ ↔ q.Holds (loc ρ) := by
  cases q with
  | ask c => exact c.compile_iff _ _
  | _ => simp [test,Holds,loc]

def row (r : B → Arms J) (x : B) : Formula (Name J B) :=
  (r x).test (fun i => point (.inl i)) (.var (.inl (.inr x))) (point (.inr x))

theorem row_iff (r : B → Arms J) (ρ : Name J B → ℝ) (x : B) :
    (row r x).Holds ρ ↔ (r x).Read (anchor ρ) (tag ρ x) (loc ρ (.inr x)) :=
  Arms.test_iff _ _ _ _ _

assert_kernel_only Query.size
assert_kernel_only Query.locality
assert_kernel_only Query.test_iff
assert_kernel_only row_iff
end TetraStereo.Combinatorics.Universal.Packing
