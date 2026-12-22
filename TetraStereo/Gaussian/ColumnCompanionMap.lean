import TetraStereo.Gaussian.ColumnCompanionCore

/-!
# Graviterra — exactness under kernels, images and intersections

The lower bounds for a kernel and image exhaust the same budget by
rank-nullity. The lower bounds for a meet and join do so by modularity.
These two arguments give exactness for arbitrary nested terms.
-/

noncomputable section
namespace Graviterra.ColumnCompanion
open Set Function ScalarTerms ScalarTable ColumnInvariant
variable {V I J K E : Type} [AddCommGroup V] [Field E] {D : Old V}
  {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S}
  {P R : Set (J → V)} {Q Z : Set (I × J → V)}
  {f : E →+* AddMonoid.End V} {e : I → E} [Fintype I] [Fintype J] [Fintype K]
  {g : (J → V) → (K → V)} {G : (I × J → V) → (I × K → V)}

structure Intertwines (H : Ambient S) (D : Old V) (f : E →+* AddMonoid.End V)
    (e : I → E) (g : (J → V) → (K → V)) (G : (I × J → V) → (I × K → V)) : Prop where
  small : H.alg.has (plot g)
  large : D.has (plot G)
  action : ∀ x, G (col f e x) = col f e (g x)

theorem part_old (hg : D.has (plot g)) (hp : D.has P) : D.has (part g P) := by
  let s : J ⊕ K → Option J := Sum.elim some (fun _ => none)
  have h := D.cap hp (D.sub s hg)
  convert h using 1
  ext x
  change x ∈ P ∧ g x = 0 ↔ x ∈ P ∧ 0 = g x
  rw [eq_comm (a := g x)]

private theorem balance {d a b c x y z : ℝ} (hx : d * a ≤ x) (hy : d * b ≤ y)
    (ha : a+b = c) (hb : x+y = z) (h : d * c = z) : d * a = x ∧ d * b = y := by
  rw [← ha,mul_add,← hb] at h
  constructor <;> linarith only [hx,hy,h]

variable [Module ℚ V] (C : Context H D f e)
include C

theorem Context.full : Match H D f e (univ : Set (J → V)) univ := by
  have h := C.old (D.full (I := J))
  have eq : copies I (univ : Set (J → V)) = univ := eq_univ_of_forall fun _ _ => mem_univ _
  rwa [eq] at h

theorem Match.cap (a : Match H D f e P Q) (b : Match H D f e R Z) :
    Match H D f e (P ∩ R) (Q ∩ Z) := by
  have add (x) (hx : x ∈ plus P R) : col f e x ∈ plus Q Z := by
    obtain ⟨u,hu,v,hv,rfl⟩ := hx
    exact ⟨_,a.sends u hu,_,b.sends v hv,funext fun p => (map_add (f (e p.1)) _ _).symm⟩
  have mem (x) (hx : x ∈ P ∩ R) : col f e x ∈ Q ∩ Z := ⟨a.sends _ hx.1,b.sends _ hx.2⟩
  have sm := H.alg.cap a.small b.small
  have lg := D.cap a.large b.large
  have le₁ := C.lower (plus_has C.ranks a.small b.small)
    (ScalarMatrixRules.sum C.linear a.large b.large) add
  have le₂ := C.lower sm lg mem
  exact ⟨sm,lg,mem,(balance le₁ le₂ (modular C.ranks a.small b.small)
    (modular C.ranks (C.inside a.large) (C.inside b.large)) (by rw [mul_add,a.rank,b.rank])).2⟩

theorem Intertwines.exact_ranks (t : Intertwines H D f e g G) (a : Match H D f e P Q) :
    Match H D f e (g '' P) (G '' Q) ∧ Match H D f e (part g P) (part G Q) := by
  have im : ∀ y ∈ g '' P, col f e y ∈ G '' Q := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,a.sends _ hx,t.action _⟩
  have ker : ∀ x ∈ part g P, col f e x ∈ part G Q := by
    intro x hx
    refine ⟨a.sends x hx.1,?_⟩
    rw [t.action,hx.2]
    exact funext fun p => (f (e p.1)).map_zero
  have si := image_has t.small a.small
  have li := ScalarMatrixRules.map_image t.large a.large
  have sk := part_has t.small a.small
  have lk := part_old t.large a.large
  have h := balance (C.lower si li im) (C.lower sk lk ker)
    (nullity C.ranks t.small a.small).symm
    (nullity C.ranks (C.inside t.large) (C.inside a.large)).symm a.rank
  exact ⟨⟨si,li,im,h.1⟩,⟨sk,lk,ker,h.2⟩⟩

theorem Intertwines.preimage (t : Intertwines H D f e g G)
    {A : Set (K → V)} {B : Set (I × K → V)} (a : Match H D f e A B) :
    Match H D f e (g ⁻¹' A) (G ⁻¹' B) := by
  obtain ⟨im,ker⟩ := t.exact_ranks C C.full
  refine ⟨pre_has t.small a.small,ScalarMatrixRules.map_preimage t.large a.large,?_,?_⟩
  · intro x hx
    rw [mem_preimage,t.action]
    exact a.sends _ hx
  rw [pre_dim C.ranks t.small a.small,pre_dim C.ranks (C.inside t.large) (C.inside a.large),
    mul_add,(a.cap C im).rank,ker.rank]

#print axioms part_old
#print axioms Context.full
#print axioms Match.cap
#print axioms Intertwines.exact_ranks
#print axioms Intertwines.preimage

end Graviterra.ColumnCompanion
end
