import TetraStereo.Gaussian.ColumnCompanionMap

/-!
# Graviterra — recovery from the regular expansion

A matched repeated label has exactly the given inverse image along
the scalar column. Pairwise rank distances scale by the degree, so its
repeated label is unique and independent of the construction used.
-/

noncomputable section
namespace Graviterra.ColumnCompanion
open Set Function ScalarTerms ScalarTable ColumnInvariant
variable {V I J E : Type} [AddCommGroup V] [Module ℚ V] [Field E] {D : Old V}
  {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S}
  {P R : Set (J → V)} {Q Z : Set (I × J → V)}
  {f : E →+* AddMonoid.End V} {e : I → E} [Fintype I] [Fintype J]
  (C : Context H D f e)
include C

theorem Context.degree : (0 : ℝ) < Fintype.card I := by
  obtain ⟨i,_⟩ := C.point
  letI : Nonempty I := ⟨i⟩
  exact Nat.cast_pos.mpr Fintype.card_pos

theorem Match.recover (h : Match H D f e P Q) : P = col f e ⁻¹' Q := by
  have pre := pre_has (col_graph C.graph) (C.inside h.large)
  have upper := C.lower pre h.large (fun _ hx => hx)
  rw [← h.rank] at upper
  have sub : P ⊆ col f e ⁻¹' Q := fun x => h.sends x
  by_contra ne
  exact (C.ranks.strict h.small pre sub ne).not_ge (le_of_mul_le_mul_left upper C.degree)

theorem Match.metric (a : Match H D f e P Q) (b : Match H D f e R Z) :
    (Fintype.card I : ℝ) * ScalarTable.dist S P R = ScalarTable.dist S Q Z := by
  unfold ScalarTable.dist
  rw [mul_sub,mul_add,a.rank,b.rank,mul_left_comm _ (2 : ℝ),(a.cap C b).rank]

theorem Match.unique (a : Match H D f e P Q) (b : Match H D f e P Z) : Q = Z := by
  apply dist_zero C.ranks (C.inside a.large) (C.inside b.large)
  simpa only [← a.metric C b,ScalarTable.dist_self,mul_zero] using le_refl (0 : ℝ)

theorem Match.order (a : Match H D f e P Q) (b : Match H D f e R Z) :
    P ⊆ R ↔ Q ⊆ Z := by
  constructor
  · intro sub
    have h := a.cap C b
    rw [inter_eq_self_of_subset_left sub] at h
    exact fun x hx => (a.unique C h ▸ hx : x ∈ Q ∩ Z).2
  intro sub
  rw [a.recover C,b.recover C]
  exact preimage_mono sub

#print axioms Context.degree
#print axioms Match.recover
#print axioms Match.metric
#print axioms Match.unique
#print axioms Match.order

end Graviterra.ColumnCompanion
end
