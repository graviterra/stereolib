import TetraStereo.Combinatorics.UniversalChoiceRigid
import Mathlib.Analysis.Real.Cardinality

/-! # Exact cardinality of the shape spectrum

All rigid families have one proper-motion class each. One nonrigid
family alone contains continuum many different classes. The identifier
is a labelled distance and signed-volume list, with no rank assumption.
-/
namespace TetraStereo.Combinatorics.Universal.Choice
open Cell
variable {α β : Type}
open UniversalStereo HexagonCage Set Cardinal

variable {I : Type} [DecidableEq I] {atoms : List I} {cs : List (Constraint I)}

def spectrum (atoms : List I) (cs : List (Constraint I)) :=
  readings (shape atoms) '' domain (compile atoms cs)

def survey (atoms : List I) (cs : List (Constraint I)) :=
  (families atoms cs).map fun r => (r,flex atoms (compile atoms cs) r)

def countShapes (atoms : List I) (cs : List (Constraint I)) : Option ℕ :=
  let rows := survey atoms cs
  if rows.all (fun z => z.2.isNone) then some rows.length else none

theorem countShapes_eq (atoms : List I) (cs : List (Constraint I)) :
    countShapes atoms cs = if ∀ r ∈ families atoms cs, flex atoms (compile atoms cs) r = none
      then some (families atoms cs).length else none := by
  simp [countShapes,survey,List.all_eq_true]

variable [Fintype I] (full : ∀ i, i ∈ atoms)
include full

theorem fixed_count (h : ∀ r ∈ families atoms cs, flex atoms (compile atoms cs) r = none) :
    #(spectrum atoms cs) = ((families atoms cs).length : Cardinal) := by
  classical
  let L := (families atoms cs).toFinset
  have mem (r : L) : r.val ∈ families atoms cs := List.mem_toFinset.mp r.property
  have cov := covers_coordinates atoms full
  have realize (r : L) : ∃ x, States r.val x ∧ (compile atoms cs).Holds x :=
    ((verify_iff cov _ _).mp (census_sound cov (mem r))).2
  choose pose hp hf using realize
  let Q : L → spectrum atoms cs := fun r => ⟨_,pose r,hf r,rfl⟩
  have bij : Function.Bijective Q := by
    constructor
    · intro r s e
      exact Subtype.ext (distinct_families full (mem r) (mem s) (hp r) (hp s)
        ((shape_iff atoms full _ _).mp (congrArg Subtype.val e)))
    rintro ⟨_,y,hy,rfl⟩
    obtain ⟨r,hr,hb⟩ := census_covers cov (f := compile atoms cs) hy
    let s : L := ⟨r,List.mem_toFinset.mpr hr⟩
    have tags := ((verify_iff cov _ _).mp (census_sound cov hr)).1
    have path := (block_iff cov tags (hp s) (hf s) y).mp hb
    have rigid' := (flex_none full tags (hp s) (hf s)).mp (h r hr) y path
    exact ⟨s,Subtype.ext ((shape_iff atoms full _ _).mpr rigid')⟩
  rw [← Cardinal.mk_congr (Equiv.ofBijective Q bij),Cardinal.mk_fintype,
    Fintype.card_coe]
  exact congrArg Nat.cast (List.toFinset_card_of_nodup (census_nodup cov (compile atoms cs)))

theorem moving_count {r s : Record (XYZ I)} (hr : r ∈ families atoms cs)
    (h : flex atoms (compile atoms cs) r = some s) : #(spectrum atoms cs) = 𝔠 := by
  have cov := covers_coordinates atoms full
  obtain ⟨tags,x,hx,hf⟩ := (verify_iff cov _ _).mp (census_sound cov hr)
  obtain ⟨_,y,_,_,i,j,ne,all⟩ := flex_some full tags hx hf h
  let a := ‖decode x i - decode x j‖^2
  let b := ‖decode y i - decode y j‖^2
  have card : #(uIcc a b) = 𝔠 := by
    rcases lt_or_gt_of_ne (show a ≠ b from ne) with l|l
    · rw [uIcc_of_le l.le,mk_Icc_real l]
    rw [uIcc_of_ge l.le,mk_Icc_real l]
  have chooseAt (t : uIcc a b) := all t.val t.property
  choose pose path eq using chooseAt
  let Q : uIcc a b → spectrum atoms cs := fun t => ⟨_,pose t,(path t).target_mem,rfl⟩
  have inj : Function.Injective Q := by
    intro t u e
    have m := (shape_iff atoms full (pose t) (pose u)).mp (congrArg Subtype.val e)
    exact Subtype.ext ((eq t).symm.trans
      ((((sameShape_iff i _ _).mpr m).1 i j).trans (eq u)))
  apply le_antisymm
  · exact (mk_set_le _).trans (by rw [mk_list_eq_mk,mk_real])
  exact card ▸ Cardinal.mk_le_of_injective inj

theorem countShapes_spec (cs : List (Constraint I)) :
    #(spectrum atoms cs) = match countShapes atoms cs with
      | some n => (n : Cardinal)
      | none => 𝔠 := by
  rw [countShapes_eq]
  by_cases h : ∀ r ∈ families atoms cs, flex atoms (compile atoms cs) r = none
  · rw [if_pos h]
    exact fixed_count full h
  rw [if_neg h]
  push Not at h
  obtain ⟨r,hr,e⟩ := h
  obtain ⟨s,hs⟩ := Option.ne_none_iff_exists'.mp e
  exact moving_count full hr hs

assert_kernel_only countShapes_eq
assert_kernel_only fixed_count
assert_kernel_only moving_count
assert_kernel_only countShapes_spec
end TetraStereo.Combinatorics.Universal.Choice
