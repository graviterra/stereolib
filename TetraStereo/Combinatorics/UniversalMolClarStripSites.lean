import TetraStereo.Combinatorics.UniversalMolClarStripSimultaneous

/-! # Sites of a filled chain and its alternating perimeter

The sites are defined geometrically by incidence with the cells.
An alternating region which is a straight chain has no interior
sites, so its entire site set supports the alternating switch.
-/
namespace TetraStereo.Clar.Hex.Strip
open Finset Equiv Dual
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {P Q : Perm I}
  {a : Chart E} {B : Finset Point} {S V : Finset (Face B)} {T : Finset (Sites I)}

def sites (a : Chart E) (S : Finset (Face B)) :=
  univ.filter fun v => ∃ e, Touching (net a B) S e ∧ star v e

@[simp] theorem mem_sites (v : Sites I) :
    v ∈ sites a S ↔ ∃ e, Touching (net a B) S e ∧ star v e := by simp [sites]

theorem at_right {e} (h : Touching (net a B) S e) : Sum.inr (R e) ∈ sites a S :=
  (mem_sites _).mpr ⟨e,h,.inr rfl⟩

theorem at_left {e} (h : Touching (net a B) S e) : Sum.inl (L e) ∈ sites a S :=
  (mem_sites _).mpr ⟨e,h,.inl rfl⟩

theorem separate_cells (G : Solid a B) (out : none ∉ S) (d : Disjoint (sites a S) (sites a V)) :
    Disjoint S V := by
  apply disjoint_left.mpr
  intro f m n
  have k := three_arcs G (fun eq => out ((show f = none from eq) ▸ m))
  obtain ⟨e,he⟩ := card_pos.mp ((by decide : 0 < 3).trans_le k)
  have eq := (mem_filter.mp he).2
  exact disjoint_left.mp d (at_right (a := a) (e := e) (.inl (eq.symm ▸ m)))
    (at_right (a := a) (e := e) (.inl (eq.symm ▸ n)))

theorem Segment.large (L : Segment S) (G : Solid a B) : 2 < (sites a S).card := by
  obtain ⟨f,hf⟩ := L.nonempty
  have nf : f ≠ none := fun eq => L.out (eq ▸ hf)
  have sub : (incident a f).image (Sum.inr (α := I)) ⊆ sites a S := by
    intro v h
    obtain ⟨r,hr,rfl⟩ := mem_image.mp h
    obtain ⟨e,rfl,g⟩ := (mem_filter.mp hr).2
    exact at_right (e := e) (.inl (g.symm ▸ hf))
  have t := card_le_card sub
  rw [card_image_of_injective _ Sum.inr_injective,three_right G f nf] at t
  exact t

theorem Region.sites_eq (H : Region a P Q S) (G : Solid a B) (line : Segment S) :
    sites a S = block P (Moves P Q) := by
  ext v
  constructor
  · intro m
    obtain ⟨e,h,l|r⟩ := (mem_sites _).mp m
    · have t := H.left G h
      rw [line.no_core,union_empty] at t
      obtain ⟨s,hs,u⟩ := mem_image.mp t
      rw [l,in_left,← u,P.symm_apply_apply]
      exact (mem_moved _).mp hs
    have t := H.right G h
    rw [line.no_core,union_empty,mem_moved] at t
    rw [r,in_block]
    exact t
  cases v with
  | inr r =>
    rw [in_block]
    intro m
    exact at_right (a := a) (e := chosen H.hp r) (.inl (H.start m).1)
  | inl l =>
    rw [in_left]
    intro m
    have h := at_left (a := a) (S := S) (e := chosen H.hp (P.symm l)) (.inl (H.start m).1)
    simpa only [chosen_L,P.apply_symm_apply] using h

theorem Region.perimeter (H : Region a P Q S) (G : Solid a B) (line : Segment S)
    (v : Sites I) : v ∈ sites a S ↔ ∃ e, Wall (net a B) S e ∧ star v e := by
  constructor
  · rw [H.sites_eq G line]
    cases v with
    | inr r =>
      rw [in_block]
      exact fun m => ⟨_,.inl (H.start m),.inr rfl⟩
    | inl l =>
      rw [in_left]
      exact fun m => ⟨_,.inl (H.start m),.inl (congrArg Sum.inl (P.apply_symm_apply l).symm)⟩
  rintro ⟨e,h,m⟩
  exact (mem_sites _).mpr ⟨e,h.elim (fun u => .inl u.1) (fun u => .inr u.2),m⟩

theorem forward_internal (z : internal P T)
    (p : ∀ r, Sum.inr r ∈ T → Sum.inl (Q r) ∈ T) : internal Q T := by
  let W := univ.filter fun r => Sum.inr r ∈ T
  have mem (r) : r ∈ W ↔ Sum.inr r ∈ T := by simp [W]
  have bij : W.image (step P Q) = W := by
    apply eq_of_subset_of_card_le
    · intro s h
      obtain ⟨r,m,rfl⟩ := mem_image.mp h
      rw [mem,← z,follow]
      exact p r ((mem r).mp m)
    rw [card_image_of_injective _ (step P Q).injective]
  intro r
  refine ⟨?_,p r⟩
  intro h
  have m : step P Q r ∈ W := by rw [mem,← z,follow];exact h
  rw [← bij] at m
  obtain ⟨s,ms,t⟩ := mem_image.mp m
  exact (step P Q).injective t ▸ (mem s).mp ms

assert_kernel_only Segment.large
assert_kernel_only Region.perimeter
assert_kernel_only forward_internal
end
end TetraStereo.Clar.Hex.Strip
