import TetraStereo.Combinatorics.HexagonCageMotion
import TetraStereo.Combinatorics.HexagonCageSearch

/-!
# A finite inventory of all labelled proper-motion classes

The list records the boat measurements on the traversal and the actual
sign of a determinant on its first ring. Both possible signs of the
coordinate axes are tested. The measurements are read back from each
accepted rational placement, then duplicates are dropped. No assumption
that the traversal visits each ring just once is needed.
-/

namespace TetraStereo.Combinatorics.HexagonCage

open HexagonStrip

variable {I : Type} {G : I → I → Prop} {t : Plan I} {hands : List (Hand I)}

abbrev Label := List Bool × Bool

noncomputable def label (t : Plan I) (p : I → V) : Label :=
  (t.rings.map (boat p),sense t p)

def readSenseQ (t : Plan I) (q : I → P) (b : Bool) : Bool :=
  let r := t.first.src
  let v := volume (q r.a-q r.x) (q r.b-q r.x) (q r.a-q r.u)
  if b then decide (0 < v) else decide (v < 0)

def readLabel (t : Plan I) (q : I → P) (b : Bool) : Label :=
  (t.rings.map (readBoat q),readSenseQ t q b)

theorem readLabel_eq (t : Plan I) (q : I → P) (f : Axes) (o : V) :
    readLabel t q f.positive = label t (pose f o q) := by
  apply Prod.ext
  · exact List.map_congr_left (fun r _ => readBoat_eq f o q r)
  change readSenseQ t q f.positive = sense t (pose f o q)
  simp only [readSenseQ,sense,seedDet,pose_sub,f.sign]
  cases f.positive <;> simp

variable [DecidableEq I]

theorem Cover.label_iff (c : Cover G t) {p p' : I → V}
    (m : Model G hands p) (m' : Model G hands p') :
    label t p = label t p' ↔ Proper p p' := by
  rw [c.proper_iff m m']
  simp only [label,Prod.mk.injEq,List.map_inj_left,SameBoats]

abbrev Spatial (G : I → I → Prop) (hands : List (Hand I)) :=
  {p : I → V // Model G hands p}

def rigid (c : Cover G t) (hands : List (Hand I)) : Setoid (Spatial G hands) where
  r x y := Proper x.val y.val
  iseqv := {
    refl := fun x => (c.label_iff x.property x.property).mp rfl
    symm := fun {x y} h =>
      (c.label_iff y.property x.property).mp ((c.label_iff x.property y.property).mpr h).symm
    trans := fun {x y z} h k => (c.label_iff x.property z.property).mp
      (((c.label_iff x.property y.property).mpr h).trans
        ((c.label_iff y.property z.property).mpr k))
  }

abbrev ProperOrbits (c : Cover G t) (hands : List (Hand I)) := Quotient (rigid c hands)

variable [Fintype I] [DecidableRel G]

/-- Actual readback labels. Repeated assignments on the same traversal,
or assignments that produce the same spatial orbit, are counted once. -/
def inventory (G : I → I → Prop) [DecidableRel G] (t : Plan I) (hands : List (Hand I)) :
    List Label :=
  ((choices G t.rings).flatMap fun bits =>
    let q := place t bits
    ([false,true].filter (fun b => decide (Valid G hands b q))).map (readLabel t q)).dedup

theorem inventory_iff (c : Cover G t) (x : Label) :
    x ∈ inventory G t hands ↔ ∃ p, Model G hands p ∧ label t p = x := by
  simp only [inventory,List.mem_dedup,List.mem_flatMap,List.mem_map,List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨bits,_,b,⟨_,h⟩,rfl⟩
    obtain ⟨f,hf⟩ := exists_axes b
    rw [← hf] at h ⊢
    exact ⟨_, (valid_iff G f 0 hands _).mp h, (readLabel_eq t _ f 0).symm⟩
  rintro ⟨p,m,rfl⟩
  obtain ⟨bits,hb,f,o,hp,h⟩ := c.enumerates m
  refine ⟨bits,hb,f.positive,⟨?_,h⟩,?_⟩
  · cases f.positive <;> simp
  rw [hp,readLabel_eq t _ f o]

noncomputable def code (c : Cover G t) (hands : List (Hand I)) :
    ProperOrbits c hands → ↥(inventory G t hands).toFinset :=
  Quotient.lift (fun x : Spatial G hands =>
    ⟨label t x.val,List.mem_toFinset.mpr ((inventory_iff c _).mpr ⟨_,x.property,rfl⟩)⟩)
    (fun x y h => Subtype.ext ((c.label_iff x.property y.property).mpr h))

theorem code_bijective (c : Cover G t) (hands : List (Hand I)) :
    Function.Bijective (code c hands) := by
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro x y h
    exact Quotient.sound ((c.label_iff x.property y.property).mp (congrArg Subtype.val h))
  · intro x
    obtain ⟨p,m,he⟩ := (inventory_iff c _).mp (List.mem_toFinset.mp x.property)
    exact ⟨Quotient.mk _ ⟨p,m⟩,Subtype.ext he⟩

noncomputable def inventory_equiv (c : Cover G t) (hands : List (Hand I)) :
    ProperOrbits c hands ≃ ↥(inventory G t hands).toFinset :=
  Equiv.ofBijective (code c hands) (code_bijective c hands)

/-- Exact labelled carbon-only orbit count, including orientation requests. -/
theorem inventory_count (c : Cover G t) (hands : List (Hand I)) :
    Nat.card (ProperOrbits c hands) = (inventory G t hands).length := by
  have hn : (inventory G t hands).Nodup := List.nodup_dedup _
  rw [Nat.card_congr (inventory_equiv c hands),Nat.card_eq_fintype_card,
    Fintype.card_coe,List.toFinset_card_of_nodup hn]

assert_kernel_only readLabel_eq
assert_kernel_only Cover.label_iff
assert_kernel_only inventory_iff
assert_kernel_only code_bijective
assert_kernel_only inventory_count

end TetraStereo.Combinatorics.HexagonCage
