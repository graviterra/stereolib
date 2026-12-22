import TetraStereo.Gaussian.CentralPartitionAxes

/-!
# Graviterra — an alternative to splitting the invariant labels

In each invariant binary relation, test one input outside the vertical
fibre. A named operator should move that input onto some visible slope
while staying outside the vertical fibre. One can combine these tests
for arbitrarily many relations with the same vertical fibre. The
criterion follows from central events and local scalar agreement.
-/

noncomputable section
namespace Graviterra.CentralPartition
open Function Set ScalarTerms ScalarTable
variable {V E J : Type} [AddCommGroup V] [Field E] {D : Old V}
  {f : E →+* AddMonoid.End V} {B : Subfield E} {x : V}
  {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S}

def Directions (D : Old V) (f : E →+* AddMonoid.End V) (B : Subfield E) :=
  ∀ R : V → V → Prop, Binary D R → Stable D R →
    ∀ x ∈ Domain R, x ∉ Vertical R →
      ∃ U : V →+ V, D.has (ScalarTerms.graph U) ∧ U x ∉ Vertical R ∧
        ∃ b : B, R (U x) (f b.val (U x))

theorem Directions.joint (h : Directions D f B) (R : J → V → V → Prop)
    (old : ∀ j, Binary D (R j)) (inv : ∀ j, Stable D (R j))
    {W : Set V} (same : ∀ j, Vertical (R j) = W)
    (comm : ∀ b : B, ∀ U : V →+ V, D.has (ScalarTerms.graph U) →
      Function.Commute U (f b.val))
    (dom : ∀ j, x ∈ Domain (R j)) (nx : x ∉ W) (s : Finset J) :
    ∃ U : V →+ V, D.has (ScalarTerms.graph U) ∧ U x ∉ W ∧
      ∀ j ∈ s, ∃ b : B, R j (U x) (f b.val (U x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨AddMonoidHom.id V,D.diag,nx,by simp⟩
  | @insert j s _ ih =>
    obtain ⟨U,u,ne,e⟩ := ih
    have d := (inv j).domain U u x (dom j)
    obtain ⟨T,t,n,b,r⟩ := h _ (old j) (inv j) _ d (by rwa [same j])
    rw [same j] at n
    refine ⟨T.comp U,old_comp t u,n,?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact ⟨b,r⟩
    obtain ⟨a,w⟩ := e i hi
    have z := inv i T t _ _ w
    rw [comm a T t] at z
    exact ⟨a,z⟩

theorem LocalScalars.directions (h : LocalScalars D f B)
    (hd : InAmbient H D) (events : Events D) (meets : Meets D)
    (named : ∀ b : B, Central D (f b.val)) : Directions D f B := by
  intro R old inv v hv nv
  obtain ⟨_,u,c⟩ := events _ old.domain inv.domain
  obtain ⟨K,k,m⟩ := events _ old.vertical inv.vertical
  obtain ⟨T,t⟩ := old.selector hd u k
  have nz : v - K v ≠ 0 := fun eq => nv ((sub_eq_zero.mp eq).symm ▸ k.into v)
  obtain ⟨p,a,n,b,e⟩ := h.fragment events meets named (t.central inv c m) nz
  have mem : p v ∈ Domain R := inv.domain p a.1.old _ hv
  refine ⟨p,a.1.old,?_,b,?_⟩
  · intro z
    rw [map_sub,a.1.comm K k.old,k.fixes _ z,sub_self] at n
    exact n rfl
  have z := ((t.test (p v) _).mp rfl).1
  rwa [u.fixes _ mem,e] at z

theorem Directions.agreement (h : Directions D f B) : LocalScalars D f B := by
  intro T t A ha inv ne
  let R := fun x y => x ∈ A ∧ T x = y
  have old : Binary D R := D.cap (D.pull (fun _ : Unit => false) ha) t.old
  have fixed : Stable D R := by
    rintro U u x _ ⟨hx,rfl⟩
    exact ⟨inv _ u _ hx,t.comm _ u x⟩
  obtain ⟨x,hx,nx⟩ := ne
  obtain ⟨U,u,n,b,r⟩ := h R old fixed x ⟨T x,hx,rfl⟩
    (fun k => nx (k.2.symm.trans T.map_zero))
  refine ⟨b,U x,r.1,?_,r.2⟩
  intro z
  exact n ⟨z ▸ inv U u x hx,T.map_zero.trans z.symm⟩

end Graviterra.CentralPartition

#print axioms Graviterra.CentralPartition.Directions.joint
#print axioms Graviterra.CentralPartition.LocalScalars.directions
#print axioms Graviterra.CentralPartition.Directions.agreement
