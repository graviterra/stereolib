import TetraStereo.Gaussian.CentralPartitionUnary

/-!
# Graviterra — choosing a map inside an old binary relation

Project the input onto the domain and select the unique output in
the kernel of the retraction onto the vertical fibre. This construction
also yields an old generalized inverse for every old map.
-/

noncomputable section
namespace Graviterra.CentralPartition
open Function Set ScalarTerms
variable {V : Type} [AddCommGroup V] {D : Old V} {T U K : V →+ V}
  {R : V → V → Prop} {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S}

def Binary (D : Old V) (R : V → V → Prop) :=
  D.has {v : Bool → V | R (v false) (v true)}

def Domain (R : V → V → Prop) := {x | ∃ y, R x y}

def Vertical (R : V → V → Prop) := {y | R 0 y}

def Stable (D : Old V) (R : V → V → Prop) :=
  ∀ T : V →+ V, D.has (ScalarTerms.graph T) → ∀ x y, R x y → R (T x) (T y)

theorem Binary.domain (h : Binary D R) : Unary D (Domain R) :=
  D.drop (I := Unit) (D.pull (fun b : Bool => if b then none else some ()) h)

theorem Binary.vertical (h : Binary D R) : Unary D (Vertical R) :=
  D.sub (J := Unit) (fun b : Bool => if b then some () else none) h

theorem Stable.domain (h : Stable D R) : Fixed D (Domain R) := by
  rintro T ht x ⟨y,hy⟩
  exact ⟨_,h _ ht _ _ hy⟩

theorem Stable.vertical (h : Stable D R) : Fixed D (Vertical R) := by
  intro T ht y hy
  change R 0 (T y)
  exact T.map_zero ▸ h _ ht 0 y hy

theorem Binary.diff (h : Binary D R) (hd : InAmbient H D)
    {x y x' y'} (a : R x y) (b : R x' y') : R (x-x') (y-y') :=
  H.diff (hd h) (x := ScalarLift.pair x y) (y := ScalarLift.pair x' y') a b

theorem Binary.choose (h : Binary D R) (hd : InAmbient H D)
    (total : ∀ x, ∃! y, R x y) :
    ∃ T : V →+ V, D.has (ScalarTerms.graph T) ∧ ∀ x y, T x = y ↔ R x y := by
  choose t mem using fun x => (total x).exists
  have uniq (x y) (e : R x y) : y = t x := (total x).unique e (mem x)
  have d (x y : V) : t (x-y) = t x - t y := (uniq _ _ (h.diff hd (mem x) (mem y))).symm
  let T : V →+ V := {
    toFun := t
    map_zero' := by simpa using d 0 0
    map_add' := fun x y => by
      have e := d (x+y) y
      rw [add_sub_cancel_right] at e
      exact (eq_sub_iff_add_eq.mp e).symm }
  have iff (x y : V) : T x = y ↔ R x y :=
    ⟨fun e => (show t x = y from e) ▸ mem x,fun k => (uniq x y k).symm⟩
  refine ⟨T,?_,iff⟩
  have eq : ScalarTerms.graph T = {v | R (v false) (v true)} := Set.ext fun v => iff _ _
  rw [eq]
  exact h

structure Selects (D : Old V) (R : V → V → Prop) (U K T : V →+ V) : Prop where
  old : D.has (ScalarTerms.graph T)
  test : ∀ x y, T x = y ↔ R (U x) y ∧ K y = 0

theorem Binary.selector (h : Binary D R) (hd : InAmbient H D)
    (u : Retract D (Domain R) U) (k : Retract D (Vertical R) K) :
    ∃ T, Selects D R U K T := by
  have hh : Binary D (fun x y => R (U x) y ∧ K y = 0) := by
    let i : Bool → Option Bool := fun b => if b then none else some false
    let j : Bool → Option Bool := fun b => if b then some true else none
    have hr := D.drop (D.cap (D.pull i u.old) (D.pull j h))
    have he : D.has {v : Bool → V | R (U (v false)) (v true)} := by
      convert hr using 1
      ext v
      change R (U (v false)) (v true) ↔ ∃ a, U (v false) = a ∧ R a (v true)
      simp
    exact D.cap he (D.pull (fun _ : Unit => true) (old_ker k.old))
  have e (x : V) : ∃! y, R (U x) y ∧ K y = 0 := by
    obtain ⟨y,hy⟩ := u.into x
    refine ⟨y-K y,⟨?_,by rw [map_sub,k.idem,sub_self]⟩,?_⟩
    · simpa only [sub_zero] using h.diff hd hy (show R 0 (K y) from k.into _)
    rintro z ⟨hz,z0⟩
    have a : y-z ∈ Vertical R := by
      change R 0 (y-z)
      simpa only [sub_self] using h.diff hd hy hz
    have b := k.fixes _ a
    rw [map_sub,z0,sub_zero] at b
    rw [b,sub_sub_cancel]
  obtain ⟨T,t,r⟩ := hh.choose hd e
  exact ⟨T,t,r⟩

theorem Selects.central (s : Selects D R U K T) (stable : Stable D R)
    (u : Central D U) (k : Central D K) : Central D T := by
  refine ⟨s.old,?_⟩
  intro A ha x
  obtain ⟨a,b⟩ := (s.test x _).mp rfl
  apply (s.test _ _).mpr
  rw [u.comm _ ha x,k.comm _ ha _,b,A.map_zero]
  exact ⟨stable _ ha _ _ a,rfl⟩

theorem generalized_inverse (hd : InAmbient H D) (split : Splits D)
    (h : D.has (ScalarTerms.graph T)) :
    ∃ G : V →+ V, D.has (ScalarTerms.graph G) ∧ ∀ x, T (G (T x)) = T x := by
  have b : Binary D (fun x y => T y = x) := D.pull Bool.not h
  obtain ⟨_,u⟩ := split _ b.domain
  obtain ⟨_,k⟩ := split _ b.vertical
  obtain ⟨G,g⟩ := b.selector hd u k
  exact ⟨G,g.old,fun x => ((g.test (T x) _).mp rfl).1.trans (u.fixes _ ⟨x,rfl⟩)⟩

end Graviterra.CentralPartition

#print axioms Graviterra.CentralPartition.Binary.selector
#print axioms Graviterra.CentralPartition.Selects.central
#print axioms Graviterra.CentralPartition.generalized_inverse
