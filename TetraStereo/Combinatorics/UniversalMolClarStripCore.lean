import TetraStereo.Combinatorics.UniversalMolClarStripEuler
import TetraStereo.Combinatorics.UniversalMolClarFlips

/-! # Interior dimers and changes on three right sites

An interior matched edge has four incident cells at its two
ends. A change supported on exactly three right sites must be
one cell. Its three right positions form the upward triangle.
-/
namespace TetraStereo.Clar.Hex.Strip
open Finset Equiv Dual
open scoped Classical
noncomputable section
variable {I : Type*} {E : I → I → Prop} {P Q : Perm I}
  {a : Chart E} {B : Finset Point} {S : Finset (Face B)}

def pos (f : Face B) : Point := f.elim (0,0) Subtype.val

theorem actual (out : none ∉ S) {p : Point} (m : face B p ∈ S) : p ∈ B :=
  by_contra fun h => out ((face_none _).mpr h ▸ m)

theorem at_pos (out : none ∉ S) {p : Point} (m : face B p ∈ S) : pos (face B p) = p := by
  simp [pos,face,actual out m]

theorem read_pos (out : none ∉ S) {f : Face B} (m : f ∈ S) : face B (pos f) = f := by
  cases f with
  | none => exact (out m).elim
  | some p => exact face_mem p

theorem projected (out : none ∉ S) {p : Point} (m : face B p ∈ S) :
    p ∈ S.image pos := mem_image.mpr ⟨_,m,at_pos out m⟩

variable (H : Region a P Q S)
include H

theorem Region.nearby {r : I} (h : Local a S r) (e : Edge E) (he : L e = P r) :
    PairIn (net a B) S e := by
  have m := mt (H.changed_local (r := r)) (not_not.mpr h)
  have eq : Q r = P r := not_not.mp m
  have tt : Touching (net a B) S e :=
    pair_second (e := chosen H.hp r) (pair_local _ h) (.inr he.symm)
  refine ⟨tt.elim id (fun t => by_contra fun n => ?_),tt.elim (fun t => by_contra fun n => ?_) id⟩
  · obtain ⟨u,v⟩ := (H.enters _).mp ⟨n,t⟩
    exact u (by rw [Q.injective (v.trans (he.trans eq.symm)),eq])
  · obtain ⟨u,v⟩ := (H.leaves _).mp ⟨t,n⟩
    exact u (by rw [P.injective (v.trans he),eq])

variable [Fintype I]

theorem Region.four_cells (G : Solid a B) {r : I} (h : Local a S r) : 4 ≤ S.card := by
  let p := a.R r
  let l := a.L (P r)
  let Y := S.image pos
  have extra (t : Point) (n : Neighbor l t)
      (ok : face B (Hex.start t l) ∈ S ∨ face B (finish t l) ∈ S) :
      Hex.start t l ∈ Y ∧ finish t l ∈ Y := by
    have good := ok.imp (actual H.out) (actual H.out)
    obtain ⟨e,u,v⟩ := (G.cells t l n).mp good
    have pair := H.nearby h e (a.li v)
    simp only [PairIn,net,u,v] at pair
    exact ⟨projected H.out pair.1,projected H.out pair.2⟩
  have fourth : ∃ t ∈ Y, t ≠ p ∧ t ≠ west p ∧ t ≠ south p := by
    rcases around (show Neighbor l p from a.near _ _ (H.hp r)) with n|n|n
    · have v := extra (west p) (by rw [n];right;left;unfold west;exact ⟨by simp,rfl⟩)
        (.inr (by rw [show l = east (west p) from n.trans (ew p).symm,finish₁];exact h.2.1))
      refine ⟨_,v.1,?_⟩
      have e : Hex.start (west p) l = south (west p) := by
        rw [show l = east (west p) from n.trans (ew p).symm,start₁]
      rw [e];simp only [Ne,Prod.ext_iff,west,south]
      omega
    · have v := extra l (.inl ⟨rfl,rfl⟩) (.inl (by rw [start₀,n,we];exact h.1))
      refine ⟨_,v.2,?_⟩
      simp only [finish₀,n,Ne,Prod.ext_iff,west,south,east]
      omega
    · have v := extra l (.inl ⟨rfl,rfl⟩) (.inr (by rw [finish₀,n,sn];exact h.1))
      refine ⟨_,v.1,?_⟩
      simp only [start₀,n,Ne,Prod.ext_iff,west,south,north]
      omega
  obtain ⟨t,ht,n,m,b⟩ := fourth
  have set : ({t,p,west p,south p} : Finset Point) ⊆ Y :=
    insert_subset ht (insert_subset (projected H.out h.1)
      (insert_subset (projected H.out h.2.1) (singleton_subset_iff.mpr (projected H.out h.2.2))))
  have x : p ≠ west p := by simp only [west,Ne,Prod.ext_iff];omega
  have y : p ≠ south p := by simp only [south,Ne,Prod.ext_iff];omega
  have z : west p ≠ south p := by simp only [west,south,Ne,Prod.ext_iff];omega
  simpa [n,m,b,x,y,z] using (card_le_card set).trans (show Y.card ≤ S.card from card_image_le)

theorem Region.core_bound (G : Solid a B) (rich : (core a S).Nonempty) :
    (core a S).card + 3 ≤ S.card := by
  by_cases many : 1 < (core a S).card
  · exact room (a := a) H.out _ many (fun r h => (mem_core _).mp h)
  obtain ⟨r,hr⟩ := rich
  have := H.four_cells G ((mem_core r).mp hr)
  omega

theorem Region.short (G : Solid a B) (k : (moved P Q).card = 3) :
    ∃ p : B, S = {some p} ∧ (moved P Q).image a.R = {p.val,east p,north p} := by
  have bound := H.euler G
  have row := H.incidence G
  obtain ⟨r,h⟩ := H.one.active
  let U := moved P Q ∪ core a S
  have w : P r ∈ U.image P := mem_image_of_mem _ (mem_union_left _ ((mem_moved r).mpr h))
  have g := linear_bound G H (arcs a S) U (U.image P) w
    (fun _ he => H.right G ((mem_arcs _).mp he))
    (fun _ he => H.left G ((mem_arcs _).mp he)) (fun _ => (mem_arcs _).mp)
  rw [card_image_of_injective U P.injective] at g
  have u : U.card ≤ (moved P Q).card + (core a S).card := card_union_le ..
  have v := H.arc_bound G
  have zero : (core a S).card = 0 := by
    by_contra n
    have := H.core_bound G (card_pos.mp (Nat.pos_of_ne_zero n))
    omega
  obtain ⟨f,eq⟩ := card_eq_one.mp (show S.card = 1 by omega)
  obtain ⟨p,rfl⟩ := Option.ne_none_iff_exists'.mp
    (show f ≠ none from fun e => H.out (by rw [eq,e];simp))
  refine ⟨p,eq,eq_of_subset_of_card_le ?_ ?_⟩
  · intro q hq
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
    have t := (H.start ((mem_moved j).mp hj)).1
    simp only [eq,mem_singleton] at t
    have e := (face_eq _ _).mp t
    have z := start_tri (a.near j _ (H.hp j))
    change Hex.start (a.R j) (a.L (P j)) = p.val at e
    rw [e] at z
    simp only [mem_insert,mem_singleton,Prod.ext_iff,east,north]
    unfold Triangle at z
    omega
  rw [card_image_of_injective _ a.ri,k]
  exact (card_insert_le ..).trans (Nat.add_le_add_right card_le_two 1)

assert_kernel_only Region.four_cells
assert_kernel_only Region.short
end
end TetraStereo.Clar.Hex.Strip
