import TetraStereo.Gaussian.CentralPartitionRelation

/-!
# Graviterra — invariant unary labels split centrally

From an old complement obtain an old additive projection. For any
old map U and projection T onto an invariant label, T U (1-T) has
image inside that label and kills it. Its generalized inverse is old,
so the corner is zero. This forces T to commute with every old map.
-/

noncomputable section
namespace Graviterra.CentralPartition
open Function Set ScalarTerms
variable {V : Type} [AddCommGroup V] {D : Old V} {T U : V →+ V}
  {A B : Set V} {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S}

def Complemented (D : Old V) :=
  ∀ A, Unary D A → ∃ B, Unary D B ∧
    (∀ x, x ∈ A → x ∈ B → x = 0) ∧ ∀ x, ∃ y ∈ A, ∃ z ∈ B, y + z = x

/-- Only the invariant unary labels must be central summands. -/
def Events (D : Old V) :=
  ∀ A, Unary D A → Fixed D A → ∃ T, Retract D A T ∧ Central D T

def minus (T : V →+ V) := AddMonoidHom.id V - T

theorem minus_apply (T : V →+ V) (x : V) : minus T x = x - T x := rfl

variable [Module ℚ V] (lin : WithLinear D ℚ)
include lin

theorem old_minus (h : D.has (ScalarTerms.graph T)) :
    D.has (ScalarTerms.graph (minus T)) := by
  let i : Bool → Option Bool := fun b => if b then none else some false
  let j : Option Bool → Option Bool :=
    ScalarWitness.plug (fun b => if b then none else some true) (some false)
  have a := D.drop (D.cap (D.pull i h) (D.pull j lin.sum))
  convert a using 1
  ext v
  change v false - T (v false) = v true ↔ ∃ y, T (v false) = y ∧ v true + y = v false
  rw [sub_eq_iff_eq_add]
  simp [eq_comm]

theorem Central.minus (k : Central D T) :
    Central D (CentralPartition.minus T) := by
  refine ⟨old_minus lin k.old,?_⟩
  intro A ha y
  rw [minus_apply,minus_apply,map_sub,k.comm A ha y]

theorem binary_split (ha : Unary D A) (hb : Unary D B) :
    Binary D (fun x y => y ∈ A ∧ x-y ∈ B) := by
  let j : Option Bool → Option Bool :=
    ScalarWitness.plug (fun b => if b then none else some true) (some false)
  have h := D.drop (D.cap (D.pull (fun _ : Unit => none) hb) (D.pull j lin.sum))
  apply D.cap (D.pull (fun _ : Unit => true) ha)
  convert h using 1
  ext v
  change v false - v true ∈ B ↔ ∃ y ∈ B, v true + y = v false
  constructor
  · exact fun e => ⟨_,e,by abel⟩
  rintro ⟨y,hy,e⟩
  rw [← e,add_sub_cancel_left]
  exact hy

theorem Complemented.splits (h : Complemented D) (hd : InAmbient H D) : Splits D := by
  intro A ha
  obtain ⟨B,hb,dis,all⟩ := h A ha
  have one (x : V) : ∃! y, y ∈ A ∧ x-y ∈ B := by
    obtain ⟨y,hy,z,hz,rfl⟩ := all x
    refine ⟨y,⟨hy,by rwa [add_sub_cancel_left]⟩,?_⟩
    rintro a ⟨h₁,h₂⟩
    apply sub_eq_zero.mp
    refine dis _ (ha.sub hd h₁ hy) ?_
    rw [show a-y = z - (y+z-a) by abel]
    exact hb.sub hd hz h₂
  obtain ⟨T,t,e⟩ := (binary_split lin ha hb).choose hd one
  exact ⟨T,t,fun x => ((e x _).mp rfl).1,fun x hx =>
    (e _ _).mpr ⟨hx,by rw [sub_self]; exact hb.zero hd⟩⟩

theorem Retract.central (p : Retract D A T) (hd : InAmbient H D) (split : Splits D)
    (stable : Fixed D A) : Central D T := by
  refine ⟨p.old,?_⟩
  intro U h x
  let F := (T.comp U).comp (minus T)
  have old : D.has (ScalarTerms.graph F) :=
    old_comp (old_comp p.old h) (old_minus lin p.old)
  obtain ⟨G,g,r⟩ := generalized_inverse hd split old
  have m : F x ∈ A := p.into _
  have zero : minus T (G (F x)) = 0 :=
    sub_eq_zero.mpr (p.fixes _ (stable G g _ m)).symm
  have a : F x = 0 := by
    rw [← r x]
    change T (U (minus T (G (F x)))) = 0
    rw [zero,U.map_zero,T.map_zero]
  change T (U (x-T x)) = 0 at a
  rw [map_sub,map_sub,p.fixes _ (stable U h _ (p.into x))] at a
  exact sub_eq_zero.mp a

theorem Splits.events (split : Splits D) (hd : InAmbient H D) : Events D := by
  intro A ha i
  obtain ⟨T,t⟩ := split A ha
  exact ⟨T,t,t.central lin hd split i⟩

theorem Complemented.events (h : Complemented D) (hd : InAmbient H D) : Events D :=
  (h.splits lin hd).events lin hd

end Graviterra.CentralPartition

#print axioms Graviterra.CentralPartition.Complemented.splits
#print axioms Graviterra.CentralPartition.Retract.central
#print axioms Graviterra.CentralPartition.Complemented.events
