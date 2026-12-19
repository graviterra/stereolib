import TetraStereo.Combinatorics.UniversalMolDirectionCompile

/-!
# Eliminating an unoccupied planar carrier

At either end of a directed double bond the outward bond vector and a
real substituent span a plane. A missing side is a direction in the open
cone opposite the two outward bonds. Its length and exact angle are free.
This is a convention for directions, without any electron density model.
The side never adds an atom, a contact or a coordinate to the graph.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Valence.Axis
open HexagonStrip OneCenter Universal.Twist MolDirection
open MolQuery (PointMap Rows)

/-- Both vectors point out from this endpoint. -/
def Cone (axis arm v : V) : Prop :=
  ∃ u t : ℝ, 0 < u ∧ 0 < t ∧ v = -(u • arm + t • axis)

/-- An existing second arm is fixed. An absent one may be any direction
in the cone. -/
def Side (axis arm : V) (second : Option V) (v : V) : Prop :=
  match second with
  | some w => v = w
  | none => Cone axis arm v

theorem side_exists (a l : V) (s : Option V) : ∃ v, Side a l s v := by
  cases s with
  | some w => exact ⟨w,rfl⟩
  | none => exact ⟨_,1,1,one_pos,one_pos,rfl⟩

theorem cone_opposite {a l s : V} (hl : cp a l ≠ 0) (h : Cone a l s) :
    Alkene .E a l s := by
  obtain ⟨x,y,hx,_,rfl⟩ := h
  refine ⟨hl,-x,?_,neg_neg_of_pos hx⟩
  ext i
  fin_cases i <;> simp [cp] <;> ring

def Complete (g : Geometry) (a l r : V) (u v : Option V) : Prop :=
  ∃ s t, Side a l u s ∧ Side (-a) r v t ∧ Four g a l s r t

def Visible (g : Geometry) (a l r : V) (u v : Option V) : Prop :=
  Alkene g a l r ∧
  (∀ t, v = some t → Alkene (opposite g) a l t) ∧
  (∀ s, u = some s → Alkene (opposite g) a s r)

theorem complete_visible {g : Geometry} {a l r : V} {u v : Option V}
    (h : Complete g a l r u v) : Visible g a l r u v := by
  obtain ⟨s,t,hs,ht,f⟩ := h
  refine ⟨f.1,?_,?_⟩
  · rintro w rfl
    exact (show t = w from ht) ▸ f.2.1
  · rintro w rfl
    exact (show s = w from hs) ▸ f.2.2.1

theorem visible_all {g : Geometry} {a l r s t : V} {u v : Option V}
    (h : Visible g a l r u v) (hs : Side a l u s) (ht : Side (-a) r v t) :
    Four g a l s r t := by
  obtain ⟨base,right,left⟩ := h
  refine (four_iff ..).mpr ⟨base,?_,?_⟩
  · cases u with
    | none => exact cone_opposite base.1 hs
    | some w => exact (change_left base s).mp (left s (congrArg some (show s = w from hs).symm))
  · cases v with
    | none =>
      have rev := (alkene_reverse ..).mpr base
      exact (alkene_reverse ..).mp ((alkene_symm ..).mp (cone_opposite rev.1 ht))
    | some w => exact (change_right base t).mp (right t (congrArg some (show t = w from ht).symm))

theorem complete_iff (g : Geometry) (a l r : V) (u v : Option V) :
    Complete g a l r u v ↔ Visible g a l r u v := by
  refine ⟨complete_visible, fun h => ?_⟩
  obtain ⟨s,hs⟩ := side_exists a l u
  obtain ⟨t,ht⟩ := side_exists (-a) r v
  exact ⟨s,t,hs,ht,visible_all h hs ht⟩

/-- Existence and robustness to every allowed completion coincide. -/
theorem robust (g : Geometry) (a l r : V) (u v : Option V) :
    Complete g a l r u v ↔
      ∀ s t, Side a l u s → Side (-a) r v t → Four g a l s r t := by
  refine ⟨fun h _ _ => visible_all (complete_visible h),fun h => ?_⟩
  obtain ⟨s,hs⟩ := side_exists a l u
  obtain ⟨t,ht⟩ := side_exists (-a) r v
  exact ⟨s,t,hs,ht,h _ _ hs ht⟩

assert_kernel_only side_exists
assert_kernel_only cone_opposite
assert_kernel_only complete_visible
assert_kernel_only visible_all
assert_kernel_only complete_iff
assert_kernel_only robust

end TetraStereo.Combinatorics.UniversalStereo.Valence.Axis
