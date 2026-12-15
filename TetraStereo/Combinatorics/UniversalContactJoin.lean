import TetraStereo.Combinatorics.UniversalContactNested

/-!
# A single simultaneous test on coupled parameters

The allowed tuples may satisfy arbitrary additional relations. Each
contact reads one coordinate. If the domain is compact and closed
under coordinatewise maxima, the locally admissible part, if nonempty,
has a greatest tuple. Every bit attained at a locally admissible
tuple persists there. This works even when contacts repeat a coordinate
and branch choices are correlated by an arbitrary parameter-independent predicate.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan.Coupled
open Set

variable {I E : Type} {D : Set (I → ℝ)}

def MaxClosed (D : Set (I → ℝ)) := ∀ x ∈ D, ∀ y ∈ D, x ⊔ y ∈ D

theorem greatest (c : IsCompact D) (j : MaxClosed D) (ne : D.Nonempty) :
    ∃ z, IsGreatest D z := by
  letI : Nonempty D := ne.to_subtype
  suffices h : (D ∩ ⋂ x : D, Ici x.val).Nonempty by
    obtain ⟨z,hz,all⟩ := h
    exact ⟨z,hz,fun x hx => mem_iInter.mp all ⟨x,hx⟩⟩
  by_contra! h
  have dir : Directed (· ⊇ ·) (fun x : D => Ici x.val) := by
    intro x y
    exact ⟨⟨_,j _ x.property _ y.property⟩,Ici_subset_Ici.mpr le_sup_left,
      Ici_subset_Ici.mpr le_sup_right⟩
  obtain ⟨x,bad⟩ := c.elim_directed_family_closed (fun x : D => Ici x.val)
    (fun _ => isClosed_Ici) h dir
  exact not_nonempty_iff_eq_empty.mpr bad ⟨x.val,x.property,mem_Ici.mpr (le_refl x.val)⟩

structure Band where
  H : ℝ
  a : ℝ
  b : ℝ
  lo : ℝ
  hi : ℝ
  ha : 0 < a
  hb : 0 < b
  ht : H < 4
  ca : H ≤ 4-a
  cb : H ≤ 4-b

def Band.Fits (C : Band) (s : ℝ) (p : Bool) :=
  s ≤ C.H ∧ branch C.H C.a C.b p s ∈ Icc C.lo C.hi

theorem Band.closed (C : Band) (p : Bool) : IsClosed {s | C.Fits s p} :=
  isClosed_Iic.inter (isClosed_Icc.preimage (branch_cont C.ht C.a C.b p))

theorem Band.transfer (C : Band) {s t : ℝ} {p q : Bool} (st : s ≤ t)
    (a : C.Fits s p) (b : C.Fits t q) : C.Fits t p :=
  ⟨b.1,branch_transfer C.ha C.hb C.ht C.ca C.cb st b.1 a.2 b.2⟩

variable (D) (w : I → ℝ) (key : E → I) (C : E → Band)

def Local := {x ∈ D | x ≤ w ∧ ∀ e, ∃ p, (C e).Fits (x (key e)) p}

theorem compact_local (c : IsCompact D) : IsCompact (Local D w key C) := by
  have eq : Local D w key C = D ∩ (Iic w ∩ ⋂ e,
      (fun x : I → ℝ => x (key e)) ⁻¹' ({s | (C e).Fits s false} ∪
        {s | (C e).Fits s true})) := by
    ext x
    simp only [Local,mem_setOf,mem_inter_iff,mem_Iic,mem_iInter,mem_preimage,mem_union,
      Bool.exists_bool]
  rw [eq]
  exact c.inter_right (isClosed_Iic.inter (isClosed_iInter fun e =>
    (((C e).closed false).union ((C e).closed true)).preimage (continuous_apply _)))

theorem max_local (j : MaxClosed D) : MaxClosed (Local D w key C) := by
  rintro x ⟨hx,bx,ax⟩ y ⟨hy,by',ay⟩
  refine ⟨j x hx y hy,sup_le bx by',fun e => ?_⟩
  change ∃ p, (C e).Fits (max (x (key e)) (y (key e))) p
  rcases le_total (x (key e)) (y (key e)) with le | ge
  · rw [max_eq_right le]
    exact ay e
  rw [max_eq_left ge]
  exact ax e

def Works (x : I → ℝ) (b : E → Bool) :=
  x ∈ D ∧ x ≤ w ∧ ∀ e, (C e).Fits (x (key e)) (b e)

theorem simultaneous (c : IsCompact D) (j : MaxClosed D)
    (ne : (Local D w key C).Nonempty) :
    ∃ z, IsGreatest (Local D w key C) z ∧
      ∀ b, (∃ x, Works D w key C x b) ↔ Works D w key C z b := by
  obtain ⟨z,hz⟩ := greatest (compact_local D w key C c) (max_local D w key C j) ne
  refine ⟨z,hz,fun b => ⟨?_,fun ok => ⟨z,ok⟩⟩⟩
  rintro ⟨x,hx,bx,ax⟩
  have le : x ≤ z := hz.2 (show x ∈ Local D w key C from ⟨hx,bx,fun e => ⟨_,ax e⟩⟩)
  refine ⟨hz.1.1,hz.1.2.1,fun e => ?_⟩
  obtain ⟨_,fit⟩ := hz.1.2.2 e
  exact (C e).transfer (le _) (ax e) fit

assert_kernel_only greatest
assert_kernel_only Band.transfer
assert_kernel_only compact_local
assert_kernel_only max_local
assert_kernel_only simultaneous
end TetraStereo.Combinatorics.Universal.Flip.Fan.Coupled
