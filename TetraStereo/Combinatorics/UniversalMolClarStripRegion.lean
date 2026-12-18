import TetraStereo.Combinatorics.UniversalMolClarStripOrbit

/-! # The region bounded by a single positively oriented change

The indicator of the region is a height difference. At a shared
vertex of a departing and a returning boundary edge their inner
faces either coincide or the third edge leads from the returning
face to the departing face. This applies also to exterior faces.
-/
namespace TetraStereo.Clar.Hex.Strip
open Finset Equiv Dual
open scoped Classical
noncomputable section
variable {I : Type*} {E : I → I → Prop} {P Q : Perm I}
    {a : Chart E} {B : Finset Point} {S : Finset (Face B)}

def mark (S : Finset (Face B)) (f : Face B) : ℤ := if f ∈ S then 1 else 0

structure Region (a : Chart E) (P Q : Perm I) (S : Finset (Face B)) : Prop where
  hp : Allowed E P
  hq : Allowed E Q
  one : Single P Q
  out : none ∉ S
  inc : ∀ e, drop (net a B) (mark S) e = price P e - price Q e

def Region.first (H : Region a P Q S) (r : I) := (net a B).s (chosen H.hp r)
def Region.last (H : Region a P Q S) (r : I) := (net a B).t (chosen H.hq r)

def Out (D : Net (Edge E) (Face B)) (S : Finset (Face B)) (e : Edge E) :=
  D.s e ∈ S ∧ D.t e ∉ S
def Into (D : Net (Edge E) (Face B)) (S : Finset (Face B)) (e : Edge E) :=
  D.s e ∉ S ∧ D.t e ∈ S
def Touching (D : Net (Edge E) (Face B)) (S : Finset (Face B)) (e : Edge E) :=
  D.s e ∈ S ∨ D.t e ∈ S

variable (H : Region a P Q S)
include H

theorem Region.leaves (e : Edge E) :
    Out (net a B) S e ↔ Moves P Q (R e) ∧ P (R e) = L e := by
  have h := H.inc e
  simp only [Moves,Out,drop,mark,price] at h ⊢
  split_ifs at h <;> first | omega | grind

theorem Region.enters (e : Edge E) :
    Into (net a B) S e ↔ Moves P Q (R e) ∧ Q (R e) = L e := by
  have h := H.inc e
  simp only [Moves,Into,drop,mark,price] at h ⊢
  split_ifs at h <;> first | omega | grind

theorem Region.start {r : I} (h : Moves P Q r) :
    Out (net a B) S (chosen H.hp r) := (H.leaves _).mpr ⟨h,rfl⟩

theorem Region.stop {r : I} (h : Moves P Q r) :
    Into (net a B) S (chosen H.hq r) := (H.enters _).mpr ⟨h,rfl⟩

theorem Region.nonempty : S.Nonempty := by
  obtain ⟨r,h⟩ := H.one.active
  exact ⟨H.first r,(H.start h).1⟩

theorem Region.no_exit (e : Edge E) (h : ¬Moves P Q (R e)) :
    (net a B).s e ∈ S ↔ (net a B).t e ∈ S :=
  ⟨fun x => by_contra fun n => h ((H.leaves _).mp ⟨x,n⟩).1,
   fun y => by_contra fun n => h ((H.enters _).mp ⟨n,y⟩).1⟩

theorem Region.changed_local {r : I} (m : Moves P Q r) : ¬Local a S r :=
  fun h => (H.start m).2 (pair_local (chosen H.hp r) h).2

omit H

theorem four {V : Type*} (x y z : V) {r s t u : V}
    (a : r = x ∨ r = y ∨ r = z) (b : s = x ∨ s = y ∨ s = z)
    (c : t = x ∨ t = y ∨ t = z) (d : u = x ∨ u = y ∨ u = z)
    (ab : r ≠ s) (ca : t ≠ r) (cb : t ≠ s) (da : u ≠ r) (db : u ≠ s) : t = u := by
  have sub : ({r,s,t,u} : Finset V) ⊆ {x,y,z} := by
    simp only [insert_subset_iff,singleton_subset_iff,mem_insert,mem_singleton]
    exact ⟨a,b,c,d⟩
  by_contra e
  have num := (card_le_card sub).trans ((card_insert_le ..).trans
    (Nat.add_le_add_right card_le_two 1))
  simp [ab,ca.symm,cb.symm,da.symm,db.symm,e] at num

theorem fourth (a : Chart E) {side : Edge E → I} (hs : side = R ∨ side = L)
    {e d b c : Edge E} (ed : side d = side e) (eb : side b = side e)
    (ec : side c = side e) (ne : e ≠ d) (be : b ≠ e) (bd : b ≠ d)
    (ce : c ≠ e) (cd : c ≠ d) : b = c := by
  rcases hs with rfl|rfl
  · have fit (i : Edge E) (z : R i = R e) := around (z ▸ a.near _ _ i.property :
        Neighbor (a.L (L i)) (a.R (R e)))
    have uniq {i j : Edge E} (h : R i = R j) (n : i ≠ j) : a.L (L i) ≠ a.L (L j) :=
      fun e => n (ext_edge h (a.li e))
    exact ext_edge (eb.trans ec.symm) (a.li (four _ _ _ (fit e rfl) (fit d ed) (fit b eb)
      (fit c ec) (uniq ed.symm ne) (uniq eb be) (uniq (eb.trans ed.symm) bd)
      (uniq ec ce) (uniq (ec.trans ed.symm) cd)))
  · have fit (i : Edge E) (z : L i = L e) := behind (z ▸ a.near _ _ i.property :
        Neighbor (a.L (L e)) (a.R (R i)))
    have uniq {i j : Edge E} (h : L i = L j) (n : i ≠ j) : a.R (R i) ≠ a.R (R j) :=
      fun e => n (ext_edge (a.ri e) h)
    exact ext_edge (a.ri (four _ _ _ (fit e rfl) (fit d ed) (fit b eb) (fit c ec)
      (uniq ed.symm ne) (uniq eb be) (uniq (eb.trans ed.symm) bd)
      (uniq ec ce) (uniq (ec.trans ed.symm) cd))) (eb.trans ec.symm)

variable [Fintype I]

theorem unequal (G : Solid a B) (e : Edge E) : (net a B).s e ≠ (net a B).t e := by
  by_cases m : (net a B).s e = none
  · have t := (G.cells _ _ (a.near (R e) (L e) e.property)).mpr ⟨e,rfl,rfl⟩
    simp only [net,face_none] at m
    rw [show (net a B).s e = none from (face_none _).mpr m]
    exact Ne.symm fun h => (face_none _).mp h (t.resolve_left m)
  exact different a e m

theorem third (G : Solid a B) {side : Edge E → I} (hs : side = R ∨ side = L)
    {e d : Edge E} (ed : side d = side e) (ne : e ≠ d)
    (diff : (net a B).s e ≠ (net a B).t d) :
    ∃ b : Edge E, side b = side e ∧ b ≠ e ∧ b ≠ d ∧
      (net a B).s b = (net a B).t d ∧ (net a B).t b = (net a B).s e := by
  obtain ⟨b,hb,bt⟩ := (line_side G side hs (side e) _).mp ⟨e,rfl,rfl⟩
  obtain ⟨c,hc,cs⟩ := (line_side G side hs (side e) _).mpr ⟨d,ed,rfl⟩
  have be : b ≠ e := by rintro rfl;exact unequal G b bt.symm
  have bd : b ≠ d := by rintro rfl;exact diff bt.symm
  have ce : c ≠ e := by rintro rfl;exact diff cs
  have cd : c ≠ d := by rintro rfl;exact unequal G c cs
  have eq := fourth a hs ed hb hc ne be bd ce cd
  exact ⟨b,hb,be,bd,eq.symm ▸ cs,bt⟩

assert_kernel_only Region.leaves
assert_kernel_only third
end
end TetraStereo.Clar.Hex.Strip
