import TetraStereo.Gaussian.CentralPartitionLocal

/-!
# Graviterra — an algebraic spectral criterion for the center

A central old map has a canonical projection onto each scalar agreement
space. Distinct agreement spaces give disjoint masks. They separate the
space if and only if every nonzero invariant unary label sees an agreement
vector. No finite or countable support of the scalar field is assumed.
-/

noncomputable section
namespace Graviterra.CentralPartition
open Function Set ScalarTerms
variable {V E : Type} [AddCommGroup V] [Field E] {D : Old V} {T : V →+ V}
  {f : E →+* AddMonoid.End V} {B : Subfield E} {x : V} {p : B → V →+ V}
  {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S}

structure Resolution (D : Old V) (f : E →+* AddMonoid.End V) (B : Subfield E)
    (T : V →+ V) (p : B → V →+ V) : Prop where
  project : ∀ b : B, Retract D {x | T x = f b.val x} (p b)
  central : ∀ b, Central D (p b)

structure Spectrum (D : Old V) (f : E →+* AddMonoid.End V) (B : Subfield E)
    (T : V →+ V) (p : B → V →+ V) : Prop extends Resolution D f B T p where
  total : ∀ x, (∀ b, p b x = 0) → x = 0

theorem cancel_scalar {a b : E} (ne : a ≠ b) (e : f a x = f b x) : x = 0 := by
  have z : f (a-b) x = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr e
  have h : (f (a-b)⁻¹ * f (a-b)) x = 0 :=
    (congrArg (f (a-b)⁻¹) z).trans (f _).map_zero
  rw [← map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr ne),map_one] at h
  exact h

theorem Resolution.orthogonal (sp : Resolution D f B T p) {a b : B} (ne : a ≠ b) (x : V) :
    p a (p b x) = 0 := by
  have u : T (p a (p b x)) = f a.val (p a (p b x)) := (sp.project a).into _
  have v : T (p a (p b x)) = f b.val (p a (p b x)) := by
    rw [(sp.central a).comm _ (sp.central b).old x]
    exact (sp.project b).into _
  exact cancel_scalar (fun e => ne (Subtype.ext e)) (u.symm.trans v)

theorem Resolution.unique (sp : Resolution D f B T p) {q : B → V →+ V}
    (sq : Resolution D f B T q) : p = q := by
  funext b
  apply AddMonoidHom.ext
  intro x
  exact ((sq.project b).fixes _ ((sp.project b).into x)).symm.trans
    (((sq.central b).comm _ (sp.central b).old x).trans
      ((sp.project b).fixes _ ((sq.project b).into x)))

theorem Spectrum.agreement (sp : Spectrum D f B T p)
    {A : Set V} (inv : Fixed D A) (ha : ∃ x ∈ A, x ≠ 0) :
    ∃ b : B, ∃ y ∈ A, y ≠ 0 ∧ T y = f b.val y := by
  obtain ⟨x,hx,nx⟩ := ha
  obtain ⟨b,hb⟩ := not_forall.mp (mt (sp.total x) nx)
  exact ⟨b,p b x,inv _ (sp.central b).old _ hx,hb,(sp.project b).into _⟩

variable (split : Events D) (meets : Meets D) (named : ∀ b : B, Central D (f b.val))
include split named

theorem resolution (t : Central D T) : ∃! p, Resolution D f B T p := by
  have u (b : B) := old_equal t.old (named b).old
  choose p r c using fun b => split _ (u b) (t.equal (named b))
  exact ⟨p,⟨r,c⟩,fun _ k => k.unique ⟨r,c⟩⟩

include meets

theorem LocalScalars.spectrum (h : LocalScalars D f B) (t : Central D T) :
    ∃ p, Spectrum D f B T p := by
  obtain ⟨p,q,_⟩ := resolution split named t
  refine ⟨p,q,?_⟩
  intro x hx
  by_contra n
  let A := {v | ∀ b, p b v = 0}
  have o : Unary D A := meets (fun b => {v | p b v = 0}) (fun b => old_ker (q.project b).old)
  have i : Fixed D A := fun U hu v hv b => (q.central b).ker U hu v (hv b)
  obtain ⟨b,y,hy,ny,e⟩ := h T t A o i ⟨x,hx,n⟩
  exact ny (((q.project b).fixes y e).symm.trans (hy b))

theorem spectral_iff : LocalScalars D f B ↔
    ∀ T : V →+ V, Central D T → ∃! p, Spectrum D f B T p := by
  constructor
  · intro h T t
    obtain ⟨p,hp⟩ := h.spectrum split meets named t
    exact ⟨p,hp,fun _ k => k.toResolution.unique hp.toResolution⟩
  intro h T t A _ i a
  obtain ⟨p,hp,_⟩ := h T t
  exact hp.agreement i a

end Graviterra.CentralPartition

#print axioms Graviterra.CentralPartition.Resolution.orthogonal
#print axioms Graviterra.CentralPartition.resolution
#print axioms Graviterra.CentralPartition.spectral_iff
