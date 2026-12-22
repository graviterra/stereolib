import TetraStereo.Gaussian.CentralPartitionSpectrum

/-!
# Graviterra — finite scalar partitions of a central operator

A step operator is a finite sum of visible scalars on pairwise disjoint
central masks, with value zero outside those masks. Truncate the spectral
family without choosing bases, using the projection onto the common kernel
of finitely many masks. This also proves the truncation is an old map.
-/

noncomputable section
namespace Graviterra.CentralPartition
open Function Set ScalarTerms
variable {V E : Type} [AddCommGroup V] [Field E] {D : Old V} {T U K : V →+ V}
  {f : E →+* AddMonoid.End V} {B : Subfield E} {p : B → V →+ V}
  {s : Finset B} {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S}

def StepOn (D : Old V) (f : E →+* AddMonoid.End V) (B : Subfield E)
    (U : V →+ V) (s : Finset B) :=
  ∃ p : B → V →+ V, (∀ b ∈ s, Mask D (p b)) ∧
    (∀ b ∈ s, ∀ c ∈ s, b ≠ c → ∀ x, p b (p c x) = 0) ∧
    ∀ x, U x = ∑ b ∈ s, f b.val (p b x)

def Step (D : Old V) (f : E →+* AddMonoid.End V) (B : Subfield E) (U : V →+ V) :=
  ∃ s, StepOn D f B U s

def tail (p : B → V →+ V) (s : Finset B) : Set V := {x | ∀ b ∈ s, p b x = 0}

theorem Resolution.tail_unary (sp : Resolution D f B T p) (s : Finset B) :
    Unary D (tail p s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : tail p ∅ = univ := by ext; simp [tail]
    rw [e]
    exact D.full
  | @insert b s _ ih =>
    have e : tail p (insert b s) = {x | p b x = 0} ∩ tail p s := by
      ext; simp [tail]
    rw [e]
    exact (old_ker (sp.central b).old).cap ih

theorem Resolution.tail_fixed (sp : Resolution D f B T p) (s : Finset B) :
    Fixed D (tail p s) := fun A ha x hx b hb => (sp.central b).ker A ha x (hx b hb)

theorem Resolution.rest (sp : Resolution D f B T p) (s : Finset B) (x : V) :
    x - ∑ b ∈ s, p b x ∈ tail p s := by
  intro b hb
  rw [map_sub,map_sum,Finset.sum_eq_single_of_mem b hb]
  · rw [(sp.project b).idem,sub_self]
  intro c _ ne
  exact sp.orthogonal (Ne.symm ne) x

theorem Resolution.decompose (sp : Resolution D f B T p) (k : Retract D (tail p s) K) (x : V) :
    minus K x = ∑ b ∈ s, p b x := by
  have e := k.fixes _ (sp.rest s x)
  have z : ∑ b ∈ s, K (p b x) = 0 := by
    apply Finset.sum_eq_zero
    intro b hb
    rw [← (sp.central b).comm K k.old x]
    exact k.into x b hb
  rw [map_sub,map_sum,z,sub_zero] at e
  rw [minus_apply,e,sub_sub_cancel]

theorem Resolution.step (sp : Resolution D f B T p) (k : Retract D (tail p s) K) :
    StepOn D f B (T.comp (minus K)) s := by
  refine ⟨p,fun b _ => ⟨sp.central b,(sp.project b).idem⟩,
    fun _ _ _ _ e => sp.orthogonal e,?_⟩
  intro x
  rw [AddMonoidHom.comp_apply,sp.decompose k,map_sum]
  exact Finset.sum_congr rfl fun b _ => (sp.project b).into x

theorem StepOn.agrees (step : StepOn D f B U s) (named : ∀ b : B, Central D (f b.val))
    {A : Set V} (inv : Fixed D A) (t : Central D T)
    {x : V} (hx : x ∈ A) (nx : x ≠ 0) (eq : T x = U x) :
    ∃ b : B, (b ∈ s ∨ b = 0) ∧ ∃ y ∈ A, y ≠ 0 ∧ T y = f b.val y := by
  obtain ⟨p,m,o,e⟩ := step
  by_cases z : ∀ b ∈ s, p b x = 0
  · refine ⟨0,Or.inr rfl,x,hx,nx,?_⟩
    rw [eq,e,Finset.sum_eq_zero (fun b hb => by rw [z b hb,(f _).map_zero])]
    rw [Subfield.coe_zero,map_zero]
    rfl
  push Not at z
  obtain ⟨b,hb,n⟩ := z
  have c := (m b hb).1
  refine ⟨b,Or.inl hb,p b x,inv _ c.old _ hx,n,?_⟩
  rw [t.comm _ c.old x,eq,e,map_sum,Finset.sum_eq_single_of_mem b hb]
  · rw [← (named b).comm _ c.old,(m b hb).2]
  intro d hd ne
  rw [← (named d).comm _ c.old,o b hb d hd (Ne.symm ne),(f _).map_zero]

theorem Step.agrees (step : Step D f B U) (named : ∀ b : B, Central D (f b.val))
    {A : Set V} (inv : Fixed D A) (t : Central D T)
    {x : V} (hx : x ∈ A) (nx : x ≠ 0) (eq : T x = U x) :
    ∃ b : B, ∃ y ∈ A, y ≠ 0 ∧ T y = f b.val y := by
  obtain ⟨_,h⟩ := step
  obtain ⟨b,_,k⟩ := h.agrees named inv t hx nx eq
  exact ⟨b,k⟩

end Graviterra.CentralPartition

#print axioms Graviterra.CentralPartition.Resolution.decompose
#print axioms Graviterra.CentralPartition.Resolution.step
#print axioms Graviterra.CentralPartition.Step.agrees
