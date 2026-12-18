import TetraStereo.Combinatorics.UniversalMolClarStripStraight

/-! # Following the alternating boundary

Each moved right site contributes two boundary occurrences, labelled
by the inner faces of its incoming and outgoing edges. Passing the
right site changes from incoming to outgoing. Passing a left site
changes from outgoing to the preceding incoming edge in the orbit
of the two matching permutations.
-/
namespace TetraStereo.Clar.Hex.Strip
open Finset Equiv Dual
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {P Q : Perm I}
  {a : Chart E} {B : Finset Point} {S : Finset (Face B)}

abbrev Node (P Q : Perm I) := Bool × (↥(moved P Q))

def tour (P Q : Perm I) : Perm (↥(moved P Q)) :=
  (step P Q).subtypePerm (fun _ => by simp)

def turn (P Q : Perm I) : Perm (Node P Q) where
  toFun x := if x.1 then (false,(tour P Q).symm x.2) else (true,x.2)
  invFun x := if x.1 then (false,x.2) else (true,tour P Q x.2)
  left_inv := by rintro ⟨b,r⟩;cases b <;> simp
  right_inv := by rintro ⟨b,r⟩;cases b <;> simp

theorem loop (one : Single P Q) : Circuit (turn P Q) := by
  intro p hp
  have inside (x : ↥(moved P Q)) : p (true,x) ↔ p (false,x) := hp (false,x)
  have across (x : ↥(moved P Q)) : p (false,tour P Q x) ↔ p (false,x) := by
    have h : p (false,(tour P Q).symm (tour P Q x)) ↔ p (true,tour P Q x) := hp (true,tour P Q x)
    rw [symm_apply_apply] at h
    exact (h.trans (inside _)).symm
  let f (r : I) := if h : r ∈ moved P Q then p (false,⟨r,h⟩) else False
  have val (x : ↥(moved P Q)) : f x = p (false,x) := dif_pos x.property
  have same (r) (hr : Moves P Q r) : f (step P Q r) = f r := by
    let x : ↥(moved P Q) := ⟨r,(mem_moved r).mpr hr⟩
    change f (tour P Q x) = f x
    rw [val,val]
    exact propext (across _)
  rintro ⟨b,x⟩ ⟨c,y⟩
  have eq := one.constant f same x y ((mem_moved _).mp x.property) ((mem_moved _).mp y.property)
  rw [val,val] at eq
  cases b <;> cases c <;> simp only [inside,eq]

def Region.label (H : Region a P Q S) (x : Node P Q) :=
  if x.1 then H.first x.2 else H.last x.2

variable (H : Region a P Q S)
include H

theorem Region.inward (x : Node P Q) :
    H.label x ∈ S ∧ Border (net a B) S (H.label x) := by
  obtain ⟨b,r⟩ := x
  have m := (mem_moved _).mp r.property
  cases b
  · exact ⟨(H.stop m).2,_,.inr ⟨H.stop m,rfl⟩⟩
  exact ⟨(H.start m).1,_,.inl ⟨H.start m,rfl⟩⟩

theorem Region.labels {f : Face B} (u : Border (net a B) S f) :
    ∃ x, H.label x = f := by
  obtain ⟨e,v⟩ := u
  rcases v with ⟨out,eq⟩ | ⟨ent,eq⟩
  · obtain ⟨m,k⟩ := (H.leaves e).mp out
    exact ⟨(true,⟨_,(mem_moved _).mpr m⟩),
      (congrArg (net a B).s (show chosen H.hp (R e) = e from ext_edge rfl k)).trans eq⟩
  obtain ⟨m,k⟩ := (H.enters e).mp ent
  exact ⟨(false,⟨_,(mem_moved _).mpr m⟩),
    (congrArg (net a B).t (show chosen H.hq (R e) = e from ext_edge rfl k)).trans eq⟩

theorem Region.hinge (G : Solid a B) {u} (c : Scale a P u)
    {r s : I} (mr : Moves P Q r) (ms : Moves P Q s) (edge : s = r ∨ Q s = P r)
    (ne : H.first r ≠ H.last s) :
    u (H.first r) = u (H.last s) + 1 ∧ Arrow (pos (H.last s)) (pos (H.first r)) := by
  let d := chosen H.hq s
  let e := chosen H.hp r
  have diff : e ≠ d := by
    intro h
    have x : r = s := congrArg R h
    exact mr (x.symm ▸ (show P r = Q s from congrArg L h).symm)
  obtain ⟨side,hs,m⟩ : ∃ side : Edge E → I, (side = R ∨ side = L) ∧ side d = side e := by
    rcases edge with h|h
    · exact ⟨R,.inl rfl,h⟩
    exact ⟨L,.inr rfl,h⟩
  obtain ⟨b,hb,be,_,p,t⟩ := third G hs m diff ne
  have blank : price P b = 0 := by
    apply if_neg
    intro k
    apply be
    rcases hs with rfl|rfl
    · exact ext_edge hb (k.symm.trans (congrArg P hb))
    exact ext_edge (P.injective (k.trans hb)) hb
  let D := net a B
  have real : PairIn D S b :=
    ⟨p.symm ▸ (H.stop ms).2,t.symm ▸ (H.start mr).1⟩
  have g := c b (fun l => H.out (l ▸ real.1)) (fun l => H.out (l ▸ real.2))
  have arrow := Arrow.of_edge H.out real
  rw [blank,drop,p,t] at g
  rw [p,t] at arrow
  exact ⟨by change u ((net a B).s e) = u ((net a B).t d) + 1;omega,arrow⟩

assert_kernel_only loop
assert_kernel_only Region.hinge

theorem Region.fall (G : Solid a B) {u} (c : Scale a P u)
    (r : ↥(moved P Q)) :
    H.first r = H.last ((tour P Q).symm r) ∨
      (u (H.first r) = u (H.last ((tour P Q).symm r)) + 1 ∧
        Arrow (pos (H.last ((tour P Q).symm r))) (pos (H.first r))) := by
  refine or_iff_not_imp_left.mpr (H.hinge G c ((mem_moved _).mp r.property)
    ((mem_moved _).mp ((tour P Q).symm r).property) (.inr ?_))
  have h : step P Q ((tour P Q).symm r) = r.val :=
    congrArg Subtype.val ((tour P Q).apply_symm_apply r)
  rw [← follow P Q ((tour P Q).symm r),h]

theorem Region.steps (G : Solid a B) {u} (c : Scale a P u) (x : Node P Q) :
    (u (H.label (turn P Q x)) = u (H.label x) ∧ H.label (turn P Q x) = H.label x) ∨
    (u (H.label (turn P Q x)) = u (H.label x) + 1 ∧
      Arrow (pos (H.label x)) (pos (H.label (turn P Q x)))) ∨
    (u (H.label x) = u (H.label (turn P Q x)) + 1 ∧
      Arrow (pos (H.label (turn P Q x))) (pos (H.label x))) := by
  obtain ⟨b,r⟩ := x
  cases b
  · by_cases h : H.first r = H.last r
    · exact .inl ⟨congrArg u h,h⟩
    have m := (mem_moved _).mp r.property
    exact .inr (.inl (H.hinge G c m m (.inl rfl) h))
  rcases H.fall G c r with eq|g
  · exact .inl ⟨congrArg u eq.symm,eq.symm⟩
  exact .inr (.inr g)

theorem Region.climbs (G : Solid a B) {u} (c : Scale a P u) :
    ∑ x, rise (turn P Q) (u ∘ H.label) x = (H.bends.card : ℤ) := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  have a (r : ↥(moved P Q)) : rise (turn P Q) (u ∘ H.label) (true,r) = 0 := by
    change max (u (H.last ((tour P Q).symm r)) - u (H.first r)) 0 = 0
    rcases H.fall G c r with eq | ⟨g,_⟩
    · rw [eq];simp
    omega
  have b (r : ↥(moved P Q)) : rise (turn P Q) (u ∘ H.label) (false,r) =
      if H.first r ≠ H.last r then 1 else 0 := by
    change max (u (H.first r) - u (H.last r)) 0 = _
    split
    · next h =>
      have m := (mem_moved _).mp r.property
      have := (H.hinge G c m m (.inl rfl) h).1
      omega
    · next h => rw [not_ne_iff.mp h];simp
  simp only [a,b,sum_const_zero,zero_add]
  exact (sum_attach (moved P Q)
    (fun r => if H.first r ≠ H.last r then (1 : ℤ) else 0)).trans (sum_boole _ _)

assert_kernel_only Region.climbs

end
end TetraStereo.Clar.Hex.Strip
