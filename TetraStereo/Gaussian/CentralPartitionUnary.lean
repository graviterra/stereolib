import TetraStereo.Gaussian.ColumnInvariantFree

/-!
# Graviterra — unary labels and central old endomorphisms

Unary retractions give a convenient sufficient condition for invariant
unary labels to be central summands. The retractions need not be central.
We later prove centrality when the image is invariant and derive
retractions from unary complements. The binary and cyclic approaches
also have versions requiring no retractions.
-/

noncomputable section
namespace Graviterra.CentralPartition
open Function Set ScalarTerms
variable {V : Type} [AddCommGroup V] {D : Old V} {T U : V →+ V}
  {A B : Set V} {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S}

def Unary (D : Old V) (A : Set V) := D.has {v : Unit → V | v () ∈ A}

def Fixed (D : Old V) (A : Set V) :=
  ∀ T : V →+ V, D.has (ScalarTerms.graph T) → ∀ x ∈ A, T x ∈ A

structure Central (D : Old V) (T : V →+ V) : Prop where
  old : D.has (ScalarTerms.graph T)
  comm : ∀ U : V →+ V, D.has (ScalarTerms.graph U) → Function.Commute T U

structure Retract (D : Old V) (A : Set V) (T : V →+ V) : Prop where
  old : D.has (ScalarTerms.graph T)
  into : ∀ x, T x ∈ A
  fixes : ∀ x ∈ A, T x = x

def Splits (D : Old V) := ∀ A, Unary D A → ∃ T, Retract D A T

def Meets (D : Old V) :=
  ∀ {J : Type} (A : J → Set V), (∀ j, Unary D (A j)) → Unary D {x | ∀ j, x ∈ A j}

theorem Unary.cap (h : Unary D A) (k : Unary D B) : Unary D (A ∩ B) := D.cap h k

theorem Unary.zero (h : Unary D A) (hd : InAmbient H D) : (0 : V) ∈ A := H.zero (hd h)

theorem Unary.sub (h : Unary D A) (hd : InAmbient H D) {x y : V} (hx : x ∈ A) (hy : y ∈ A) :
    x - y ∈ A :=
  H.diff (hd h) (x := fun _ => x) (y := fun _ => y) hx hy

theorem old_ker (h : D.has (ScalarTerms.graph T)) : Unary D {x | T x = 0} :=
  D.sub (J := Unit) (fun b : Bool => if b then none else some ()) h

theorem old_equal (h : D.has (ScalarTerms.graph T)) (k : D.has (ScalarTerms.graph U)) :
    Unary D {x | T x = U x} := by
  let e : Bool → Option Unit := fun b => if b then none else some ()
  have hh := D.drop (D.cap (D.pull e h) (D.pull e k))
  unfold Unary
  convert hh using 1
  ext v
  change T (v ()) = U (v ()) ↔ ∃ y, T (v ()) = y ∧ U (v ()) = y
  simp [eq_comm]

theorem old_comp (h : D.has (ScalarTerms.graph T)) (k : D.has (ScalarTerms.graph U)) :
    D.has (ScalarTerms.graph (T.comp U)) := by
  let a : Bool → Option Bool := fun b => if b then none else some false
  let b : Bool → Option Bool := fun b => if b then some true else none
  have hh := D.drop (D.cap (D.pull a k) (D.pull b h))
  convert hh using 1
  ext v
  change T (U (v false)) = v true ↔ ∃ y, U (v false) = y ∧ T y = v true
  simp

theorem Retract.idem (r : Retract D A T) (x : V) : T (T x) = T x := r.fixes _ (r.into x)

theorem Retract.unary (r : Retract D A T) : Unary D A := by
  have e : A = {x | T x = (AddMonoidHom.id V) x} :=
    Set.ext fun x => ⟨r.fixes x,fun h => (show T x = x from h) ▸ r.into x⟩
  rw [e]
  exact old_equal r.old (U := AddMonoidHom.id V) D.diag

theorem Central.ker (h : Central D T) : Fixed D {x | T x = 0} :=
  fun U hu x hx => (h.comm U hu x).trans ((congrArg U hx).trans U.map_zero)

theorem Fixed.cap (h : Fixed D A) (k : Fixed D B) : Fixed D (A ∩ B) :=
  fun U hu x hx => ⟨h U hu x hx.1,k U hu x hx.2⟩

end Graviterra.CentralPartition

#print axioms Graviterra.CentralPartition.old_equal
#print axioms Graviterra.CentralPartition.old_comp
#print axioms Graviterra.CentralPartition.Retract.unary
#print axioms Graviterra.CentralPartition.Central.ker
