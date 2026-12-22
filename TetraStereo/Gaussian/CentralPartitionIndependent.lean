import TetraStereo.Gaussian.CentralPartitionLocal
import TetraStereo.Gaussian.ColumnInvariantInterpolation

/-!
# Graviterra — independent columns admit no central relation on a vector

The coefficients are central old operators. They may vary from one
event to another. A single nonzero output would give a central mask
where all the coefficients become ordinary visible scalars. Interpolating
the independent column there would contradict that nonzero output.
-/

noncomputable section
namespace Graviterra.CentralPartition
open Function Set ScalarTerms
variable {V I J E : Type} [AddCommGroup V] [Field E] {D : Old V}
  {f : E →+* AddMonoid.End V} {B : Subfield E} {a : I → E}
  {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S}

theorem scalar_sum [Fintype J] (f : E →+* AddMonoid.End V)
    (ind : LinearIndependent B a) (i : I) (j : J → I) (dis : ∀ k, j k ≠ i)
    (x : V) (c : B) (b : J → B)
    (eq : f c.val (f (a i) x) = ∑ k, f (b k).val (f (a (j k)) x)) :
    f c.val x = 0 := by
  classical
  by_cases nx : x = 0
  · rw [nx,(f _).map_zero]
  obtain ⟨L,comm,test⟩ := ColumnInvariant.interpolate f ind nx
    (fun l => if l = i then x else 0)
  have h := congrArg L eq
  rw [comm c,test,if_pos rfl,map_sum] at h
  refine h.trans (Finset.sum_eq_zero ?_)
  intro k _
  rw [comm (b k),test,if_neg (dis k),(f _).map_zero]

variable (split : Events D) (meets : Meets D)
  (named : ∀ b : B, Central D (f b.val))
  (comm : ∀ i, ∀ T : V →+ V, D.has (ScalarTerms.graph T) → Function.Commute T (f (a i)))
include split meets named comm

theorem LocalScalars.isolate [Fintype J] (h : LocalScalars D f B)
    (ind : LinearIndependent B a) (i : I) (j : J → I) (dis : ∀ k, j k ≠ i)
    {T : V →+ V} (t : Central D T) (M : J → V →+ V) (m : ∀ k, Central D (M k))
    (x : V) (eq : T (f (a i) x) = ∑ k, M k (f (a (j k)) x)) :
    T x = 0 := by
  by_contra ne
  let L : Option J → V →+ V := fun k => Option.elim k T M
  have hl : ∀ k, Central D (L k) := by
    rintro (_|k)
    · exact t
    exact m k
  obtain ⟨p,hp,nz,u⟩ := h.joint split meets named L hl ne
  obtain ⟨c,hc⟩ := u none
  change ∀ y, T (p y) = f c.val (p y) at hc
  choose b hb using fun k => u (some k)
  change ∀ k y, M k (p y) = f (b k).val (p y) at hb
  have r : f c.val (f (a i) (p x)) = ∑ k, f (b k).val (f (a (j k)) (p x)) := by
    have e := congrArg p eq
    rw [hp.1.comm T t.old,hc,comm i p hp.1.old,map_sum] at e
    refine e.trans (Finset.sum_congr rfl ?_)
    intro k _
    rw [hp.1.comm _ (m k).old,hb,comm _ p hp.1.old]
  rw [hp.1.comm T t.old,hc] at nz
  exact nz (scalar_sum f ind i j dis _ _ _ r)

end Graviterra.CentralPartition

#print axioms Graviterra.CentralPartition.scalar_sum
#print axioms Graviterra.CentralPartition.LocalScalars.isolate
