import TetraStereo.Combinatorics.UniversalMolMirrorCentered
import TetraStereo.Combinatorics.UniversalMolMirrorCollapse

/-!
# Centroid compression preserves all ordered-pair multiplicities

The marginal of the matched pairs transports the centroid even when
several labels share one position. Matching a determining frame then
recovers a single motion for every pair. The permutation of the pairs
need not arise from a permutation of the labels.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Centered
open HexagonStrip MolIdeal
open Deck (Paint census paired record orient invariant recover hit)
noncomputable section
variable {I : Type} [Fintype I] {c d : Paint I} {p q : I → V}

theorem rearrange (h : census c d p q) :
    signature false c p = signature true d q := by
  obtain ⟨g,iso,τ,e⟩ := h
  obtain ⟨σ,m⟩ := Deck.marginal (p := g ∘ p) (q := q) τ (fun t => (e t.1 t.2).1)
  change ∀ i, g (p i) = q (σ i) at m
  apply invariant (σ.prodCongr σ)
  rintro ⟨b,x⟩
  letI : Nonempty I := ⟨b⟩
  have a := center_map σ iso.1 m
  obtain ⟨ab,ax,bx⟩ := triangle_of_improper iso a (m b) (m x)
  simp only [summary,Equiv.prodCongr_apply,Prod.map,ab,ax,bx,List.cons.injEq,true_and]
  apply invariant τ
  rintro ⟨i,j⟩
  obtain ⟨mi,mj,l⟩ := e i j
  obtain ⟨ia,ib,ix,iv⟩ := reads_of_improper iso a (m b) (m x) mi
  obtain ⟨ja,jb,jx,jv⟩ := reads_of_improper iso a (m b) (m x) mj
  simp [row,record,extra,augment,orient,l,ia,ib,ix,iv,ja,jb,jx,jv]

theorem census_iff : signature false c p = signature true d q ↔ census c d p q := by
  refine ⟨fun h => ?_,rearrange⟩
  rcases isEmpty_or_nonempty I with emp|non
  · exact ⟨Michel.reflection,Michel.reflection_improper,Equiv.refl _,fun i => isEmptyElim i⟩
  obtain ⟨b,x,w⟩ := two_anchors (center p) p
  obtain ⟨⟨B,X⟩,eq⟩ := hit (summary_length false c p) (summary_length true d q) h (b,x)
  simp only [summary,List.cons.injEq] at eq
  obtain ⟨g,iso,place⟩ := w (center q) (q B) (q X) ⟨eq.1,eq.2.1,eq.2.2.1⟩
  obtain ⟨τ,perm⟩ := recover (d := 9) (r := row false c p (b,x))
    (s := row true d q (B,X)) (fun _ => rfl) (fun _ => rfl) eq.2.2.2
  refine ⟨g,iso,τ,fun i j => ?_⟩
  have e := perm (i,j)
  simp only [row,record,extra,augment,orient,Bool.false_eq_true,↓reduceIte,List.cons.injEq,
    and_true] at e
  obtain ⟨label,ia,ib,ix,iv,ja,jb,jx,jv⟩ := e
  exact ⟨(place i _).mp ⟨ia,ib,ix,by rw [iv,neg_neg]⟩,
    (place j _).mp ⟨ja,jb,jx,by rw [jv,neg_neg]⟩,label⟩

theorem direct_census_iff : signature false c p = signature false d q ↔
    census c d p (Michel.reflection ∘ q) := by
  have h : paired d d q (Michel.reflection ∘ q) :=
    ⟨Equiv.refl I,fun _ _ => rfl,Michel.reflection,Michel.reflection_improper,fun _ => rfl⟩
  rw [forward h,census_iff]

/-- Both sizes of signature distinguish exactly the same inputs. -/
theorem deck_iff (rev : Bool) : signature false c p = signature rev d q ↔
    Deck.signature false c p = Deck.signature rev d q := by
  cases rev with
  | false =>
    have h : paired d d q (Michel.reflection ∘ q) :=
      ⟨Equiv.refl I,fun _ _ => rfl,Michel.reflection,Michel.reflection_improper,fun _ => rfl⟩
    rw [direct_census_iff,Deck.forward h,Deck.census_iff]
  | true => rw [census_iff,Deck.census_iff]

assert_kernel_only rearrange
assert_kernel_only census_iff
assert_kernel_only direct_census_iff
assert_kernel_only deck_iff

end
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Centered
