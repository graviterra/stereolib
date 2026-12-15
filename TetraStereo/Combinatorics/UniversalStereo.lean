import TetraStereo.Combinatorics.UniversalStereoAlkene
import TetraStereo.Combinatorics.UniversalStereoBands
import TetraStereo.Combinatorics.UniversalStereoSegments
import TetraStereo.Combinatorics.UniversalCarbon

/-!
# A common realization compiler for finite stereochemical constraints

Every atom has one vector shared by all requests. Bond and nonbond
labels record the intended use of an explicit distance interval. They
have the same metric interpretation and imply no hidden graph tests.
The bend interval is for a cosine, not an angle measured in radians.
Handedness uses the indicated order of three vectors at a reference
point. E/Z requires already selected ligands in left, A, B, right order.
Only indicated pairs of closed segments are required to be disjoint.

The resulting formula has three scalar variables per atom. It introduces
no segment, angle or tangent variables, and is independent of graph
connectivity, ring size and valence.
-/

namespace TetraStereo.Combinatorics.UniversalStereo

open HexagonStrip Universal UniversalCarbon
open scoped InnerProductSpace

inductive Constraint (I : Type) where
  | bond (i j : I) (length : Band)
  | nonbond (i j : I) (length : Band)
  | dot (i center j : I) (bounds : Band)
  | bend (i center j : I) (cosine : Band)
  | hand (origin a b c : I) (sense : Sense)
  | alkene (left a b right : I) (geometry : Geometry)
  | disjoint (a b c d : I)
  deriving Repr, DecidableEq

def Separated (a b c d : V) : Prop :=
  ∀ s t : ℝ, s ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 →
    a + s • (b-a) ≠ c + t • (d-c)

theorem separated_iff (a b c d : V) :
    Separated a b c d ↔ ¬ HexagonCage.meets (b-a) (d-c) (c-a) := by
  constructor
  · rintro h ⟨s,t,hs,ht,he⟩
    apply h s t hs ht
    rw [he,← add_assoc,add_sub_cancel]
  · intro h s t hs ht he
    apply h
    refine ⟨s,t,hs,ht,?_⟩
    apply add_left_cancel (a:=a)
    rw [he,← add_assoc,add_sub_cancel]

variable {I α : Type}

def Constraint.Holds (p : I → V) : Constraint I → Prop
  | .bond i j b | .nonbond i j b => b.contains ‖p i - p j‖
  | .dot i x j b => b.contains ⟪p i-p x,p j-p x⟫_ℝ
  | .bend i x j b => Bend b (p i-p x) (p j-p x)
  | .hand x i j k s => s.accepts (det (p i-p x) (p j-p x) (p k-p x))
  | .alkene l a b r g => Alkene g (p b-p a) (p l-p a) (p r-p b)
  | .disjoint a b c d => Separated (p a) (p b) (p c) (p d)

def Constraint.compile (v : I → Vec α) : Constraint I → Formula α
  | .bond i j b | .nonbond i j b => distanceTest b (minus (v i) (v j))
  | .dot i x j b => dotTest b (minus (v i) (v x)) (minus (v j) (v x))
  | .bend i x j b => bendTest b (minus (v i) (v x)) (minus (v j) (v x))
  | .hand x i j k s => s.test
      (detExpr (minus (v i) (v x)) (minus (v j) (v x)) (minus (v k) (v x)))
  | .alkene l a b r g =>
      alkeneTest g (minus (v b) (v a)) (minus (v l) (v a)) (minus (v r) (v b))
  | .disjoint a b c d => .not
      (contactTest (minus (v b) (v a)) (minus (v d) (v c)) (minus (v c) (v a)))

theorem Constraint.compile_iff (v : I → Vec α) (ρ : α → ℝ) (c : Constraint I) :
    (c.compile v).Holds ρ ↔ c.Holds (fun i => Vec.realize ρ (v i)) := by
  cases c <;> simp [compile,Holds,distanceTest_iff,dotTest_iff,bendTest_iff,
    Sense.test_iff,alkeneTest_iff,contactTest_iff,separated_iff]

def Realizes (cs : List (Constraint I)) (p : I → V) : Prop :=
  Function.Injective p ∧ ∀ c ∈ cs, c.Holds p

abbrev Coord (I : Type) := I × Fin 3

def position (i : I) : Vec (Coord I) := fun k => .var (i,k)

noncomputable def decode (ρ : Coord I → ℝ) (i : I) : V := Vec.realize ρ (position i)

def encode (p : I → V) (i : Coord I) : ℝ := p i.1 i.2

theorem decode_encode (p : I → V) : decode (encode p) = p := by
  funext i
  ext k
  rfl

def coordinates (atoms : List I) : List (Coord I) := atoms.product (List.finRange 3)

theorem covers_coordinates (atoms : List I) (full : ∀ i, i ∈ atoms) :
    ∀ x, x ∈ coordinates atoms := by
  rintro ⟨i,j⟩
  exact List.mem_product.mpr ⟨full _,List.mem_finRange _⟩

variable [DecidableEq I]

def tests (atoms : List I) (cs : List (Constraint I)) (v : I → Vec α) : Formula α :=
  .and (distinct atoms v) (.all cs fun c => c.compile v)

theorem tests_iff (atoms : List I) (cs : List (Constraint I)) (v : I → Vec α)
    (ρ : α → ℝ) (full : ∀ i, i ∈ atoms) :
    (tests atoms cs v).Holds ρ ↔ Realizes cs (fun i => Vec.realize ρ (v i)) := by
  simp only [tests,distinct,Formula.Holds,Formula.holds_all,List.mem_filter,
    decide_eq_true_eq,full,true_and,true_implies,vecEq_iff,Constraint.compile_iff,Realizes]
  exact and_congr_left' ⟨fun h i j e => by_contra (fun n => h i j n e),
    fun h i j n => h.ne n⟩

def compile (atoms : List I) (cs : List (Constraint I)) : Formula (Coord I) :=
  tests atoms cs position

theorem compile_iff (atoms : List I) (cs : List (Constraint I)) (ρ : Coord I → ℝ)
    (full : ∀ i, i ∈ atoms) :
    (compile atoms cs).Holds ρ ↔ Realizes cs (decode ρ) :=
  tests_iff atoms cs position ρ full

theorem existence_iff (atoms : List I) (cs : List (Constraint I))
    (full : ∀ i, i ∈ atoms) :
    (compile atoms cs).Sat ↔ ∃ p, Realizes cs p := by
  constructor
  · rintro ⟨ρ,h⟩
    exact ⟨decode ρ,(compile_iff atoms cs ρ full).mp h⟩
  · rintro ⟨p,h⟩
    refine ⟨encode p,(compile_iff atoms cs (encode p) full).mpr ?_⟩
    rwa [decode_encode]

assert_kernel_only separated_iff
assert_kernel_only Constraint.compile_iff
assert_kernel_only covers_coordinates
assert_kernel_only tests_iff
assert_kernel_only compile_iff
assert_kernel_only existence_iff

end TetraStereo.Combinatorics.UniversalStereo
