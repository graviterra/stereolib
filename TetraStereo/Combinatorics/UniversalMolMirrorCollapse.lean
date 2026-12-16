import TetraStereo.Combinatorics.UniversalMolMirrorReconstruct
import TetraStereo.Combinatorics.UniversalMolMirrorMultiplicity

/-!
# The exact information retained when observed positions can coincide

An independent permutation of the ordered pairs is allowed to change
which occurrence of a site it uses. Its two observed positions and its
colour must still agree under one global motion. This describes the
fibres of the signature, including all collisions.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Deck
open Universal.Choice.Orbit.Fingerprint
noncomputable section
open HexagonStrip MolIdeal
variable {I : Type} [Fintype I] {c d : Paint I} {p q : I → V}

def census (c d : Paint I) (p q : I → V) : Prop :=
  ∃ g, Michel.improper g ∧ ∃ τ : Equiv.Perm (I × I), ∀ i j,
    g (p i) = q (τ (i,j)).1 ∧ g (p j) = q (τ (i,j)).2 ∧
    c i j = d (τ (i,j)).1 (τ (i,j)).2

theorem rearrange (h : census c d p q) :
    signature false c p = signature true d q := by
  obtain ⟨g,iso,τ,e⟩ := h
  obtain ⟨σ,m⟩ := marginal (p := g ∘ p) (q := q) τ (fun t => (e t.1 t.2).1)
  change ∀ i, g (p i) = q (σ i) at m
  apply invariant (σ.prodCongr (σ.prodCongr σ))
  rintro ⟨a,b,x⟩
  obtain ⟨ab,ax,bx⟩ := triangle_of_improper iso (m a) (m b) (m x)
  simp only [card,Equiv.prodCongr_apply,Prod.map,ab,ax,bx,List.cons.injEq,true_and]
  apply invariant τ
  rintro ⟨i,j⟩
  obtain ⟨mi,mj,l⟩ := e i j
  obtain ⟨ia,ib,ix,iv⟩ := reads_of_improper iso (m a) (m b) (m x) mi
  obtain ⟨ja,jb,jx,jv⟩ := reads_of_improper iso (m a) (m b) (m x) mj
  simp [record,orient,l,ia,ib,ix,iv,ja,jb,jx,jv]

theorem census_iff : signature false c p = signature true d q ↔ census c d p q := by
  refine ⟨fun h => ?_,rearrange⟩
  rcases isEmpty_or_nonempty I with emp|non
  · exact ⟨Michel.reflection,Michel.reflection_improper,Equiv.refl _,fun i => isEmptyElim i⟩
  obtain ⟨a,b,x,w⟩ := choose_frame p
  obtain ⟨⟨A,B,X⟩,eq⟩ := hit (card_length false c p) (card_length true d q) h (a,b,x)
  simp only [card,List.cons.injEq] at eq
  obtain ⟨g,iso,place⟩ := w (q A) (q B) (q X) ⟨eq.1,eq.2.1,eq.2.2.1⟩
  obtain ⟨τ,perm⟩ := recover (d := 9) (r := record false c p (a,b,x))
    (s := record true d q (A,B,X)) (fun _ => rfl) (fun _ => rfl) eq.2.2.2
  refine ⟨g,iso,τ,fun i j => ?_⟩
  have e := perm (i,j)
  simp only [record,orient,Bool.false_eq_true,↓reduceIte,List.cons.injEq,and_true] at e
  obtain ⟨label,ia,ib,ix,iv,ja,jb,jx,jv⟩ := e
  exact ⟨place i _ ⟨ia,ib,ix,by rw [iv,neg_neg]⟩,
    place j _ ⟨ja,jb,jx,by rw [jv,neg_neg]⟩,label⟩

assert_kernel_only rearrange
assert_kernel_only census_iff

end
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Deck

