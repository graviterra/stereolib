import TetraStereo.Combinatorics.HexagonCageBoat

/-!
# The unique hydrogen completion of a carbon placement

A missing ray extends a pair of carbon bonds to a tetrahedral triple
and has no carbon on it. The definition has no order on hydrogens.
The contact tests explicitly exempt parent atoms and same-parent pairs.
-/

namespace TetraStereo.Combinatorics.HexagonCage
open HexagonStrip HexagonFrame HexagonHydrogen

variable {I : Type} {G : I → I → Prop} {p : I → V} {hands : List (Hand I)}
  {t : Plan I}

def Missing (p : I → V) (i : I) (r : V) : Prop :=
  (∃ j k, Tetra (p j-p i) (p k-p i) r) ∧ ∀ l, p l ≠ p i + r

def Hydrogen (p : I → V) (u x : V) : Prop :=
  ∃ i r, Missing p i r ∧ u = p i ∧ x = tip u r

structure Capped (G : I → I → Prop) (p : I → V) : Prop where
  cc : ∀ i j, i ≠ j → ¬ G i j → 23716 < gap (p i) (p j)
  ch : ∀ i r, Missing p i r → ∀ j, i ≠ j → 30361 < gap (tip (p i) r) (p j)
  hh : ∀ i r, Missing p i r → ∀ j s, Missing p j s → i ≠ j →
    33856 < gap (tip (p i) r) (tip (p j) s)

theorem gap_eq (x y : V) : gap x y = 23716 * ‖x-y‖^2 := by
  rw [gap,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]; norm_num

theorem Capped.graph (h : Capped G p) : ContactGraph G p := by
  intro i j e
  by_contra hn
  have hij : i ≠ j := by intro he; rw [he,sub_self,norm_zero] at e; norm_num at e
  have k := h.cc i j hij hn
  rw [gap_eq,e] at k
  norm_num at k

theorem occupied (p : I → V) : Saturated (Set.range p) (Hydrogen p) := by
  rintro _ _ _ r ⟨i,rfl⟩ ⟨j,rfl⟩ ⟨k,rfl⟩ h
  by_cases he : ∃ l, p l = p i + r
  · exact Or.inl he
  exact Or.inr ⟨i,r,⟨⟨j,k,h⟩,not_exists.mp he⟩,rfl,rfl⟩

theorem Capped.base (h : Capped G p) (m : Model G hands p) :
    Base (Set.range p) (Hydrogen p) := by
  refine ⟨occupied p,?_,?_,?_⟩
  · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    by_cases he : i = j
    · left; rw [he,gap_eq,sub_self,norm_zero]; norm_num
    right
    by_cases eg : G i j
    · left; rw [gap_eq,m.bond i j eg,mul_one]
    exact .inr (h.cc i j he eg)
  · rintro _ _ _ ⟨i,r,hr,rfl,rfl⟩ ⟨j,rfl⟩
    by_cases he : i = j
    · subst j; left
      obtain ⟨⟨_,_,ha⟩,_⟩ := hr
      rw [gap_eq,tip,add_sub_cancel_left,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,ha.cc]
      norm_num
    exact .inr (h.ch i r hr j he)
  rintro _ _ _ _ ⟨i,r,hi,rfl,rfl⟩ ⟨j,s,hj,rfl,rfl⟩ ne
  exact h.hh i r hi j s hj (fun e => ne (congrArg p e))

theorem Capped.one_branch [Fintype I] [DecidableEq I] [DecidableRel G]
    (h : Capped G p) (m : Model G hands p) (c : Cover G t) :
    ∃ f : Axes, ∃ o : V, p = pose f o (place t (forced G)) :=
  c.single m h.graph (h.base m)

/-- The equivalence also holds with a supplied set of hydrogen sites.
An arbitrary admissible saturation contains all the mandatory sites. -/
theorem mandatory {H : V → V → Prop} (full : Saturated (Set.range p) H)
    {u x : V} (h : Hydrogen p u x) : H u x := by
  obtain ⟨i,r,⟨⟨j,k,ht⟩,he⟩,rfl,rfl⟩ := h
  exact (full ⟨i,rfl⟩ ⟨j,rfl⟩ ⟨k,rfl⟩ ht).resolve_left (not_exists.mpr he)

theorem capped_iff (m : Model G hands p) :
    Capped G p ↔ ∃ H : V → V → Prop, Saturated (Set.range p) H ∧
      (∀ i j, i ≠ j → ¬ G i j → 23716 < gap (p i) (p j)) ∧
      (∀ i x, H (p i) x → ∀ j, i ≠ j → 30361 < gap x (p j)) ∧
      (∀ i x, H (p i) x → ∀ j y, H (p j) y → i ≠ j → 33856 < gap x y) := by
  constructor
  · intro h
    refine ⟨Hydrogen p,occupied p,h.cc,?_,?_⟩
    · rintro i x ⟨k,r,hr,hk,rfl⟩ j ne
      obtain rfl := m.inj hk
      exact h.ch i r hr j ne
    rintro i x ⟨k,r,hr,hk,rfl⟩ j y ⟨l,s,hs,hl,rfl⟩ ne
    obtain rfl := m.inj hk
    obtain rfl := m.inj hl
    exact h.hh i r hr j s hs ne
  rintro ⟨H,full,cc,ch,hh⟩
  refine ⟨cc,?_,?_⟩
  · intro i r hr
    exact ch i _ (mandatory full ⟨i,r,hr,rfl,rfl⟩)
  intro i r hr j s hs
  exact hh i _ (mandatory full ⟨i,r,hr,rfl,rfl⟩) j _ (mandatory full ⟨j,s,hs,rfl,rfl⟩)

assert_kernel_only Capped.base
assert_kernel_only Capped.one_branch
assert_kernel_only capped_iff

end TetraStereo.Combinatorics.HexagonCage
