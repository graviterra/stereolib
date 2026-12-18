import TetraStereo.Combinatorics.UniversalMolClarSixPureBridge
import TetraStereo.Combinatorics.UniversalMolClarSixPureClusters

/-! # Crossing certificates for the 35 nonexceptional clusters

The first 39 slots follow the signed trades, with slot 5
unused. The last three cover the pairs between the two
negative sides of a three-element cluster.
-/
namespace TetraStereo.Clar.Patch50.Rigidity
open Six Six.Pure Packed Columns Matching
open scoped Classical
noncomputable section

def routes : Fin 42 → Route Idx := ![
  ⟨false,true,13,17,[12],[18]⟩,
  ⟨true,false,14,20,[15, 21],[]⟩,
  ⟨false,true,13,17,[12],[18]⟩,
  ⟨false,true,13,17,[12],[18]⟩,
  ⟨true,false,14,18,[13],[19]⟩,
  ⟨false,false,0,0,[],[]⟩,
  ⟨true,false,13,4,[9],[8]⟩,
  ⟨true,false,13,4,[9],[8]⟩,
  ⟨true,false,13,4,[9],[8]⟩,
  ⟨true,false,14,18,[13],[19]⟩,
  ⟨true,false,14,18,[13],[19]⟩,
  ⟨false,true,9,1,[5],[4]⟩,
  ⟨false,true,9,1,[5],[4]⟩,
  ⟨false,true,9,1,[5],[4]⟩,
  ⟨false,true,14,15,[20, 21],[]⟩,
  ⟨false,true,14,15,[20, 21],[]⟩,
  ⟨false,true,13,17,[12],[18]⟩,
  ⟨false,true,13,17,[12],[18]⟩,
  ⟨true,false,9,10,[14, 15],[]⟩,
  ⟨true,false,9,10,[14, 15],[]⟩,
  ⟨true,false,13,4,[9],[8]⟩,
  ⟨true,false,13,4,[9],[8]⟩,
  ⟨true,false,9,10,[14, 15],[]⟩,
  ⟨true,false,9,10,[14, 15],[]⟩,
  ⟨true,false,9,10,[14, 15],[]⟩,
  ⟨true,false,9,10,[14, 15],[]⟩,
  ⟨true,false,9,10,[14, 15],[]⟩,
  ⟨true,false,13,4,[9],[8]⟩,
  ⟨true,false,13,4,[9],[8]⟩,
  ⟨true,false,13,4,[9],[8]⟩,
  ⟨true,false,13,4,[9],[8]⟩,
  ⟨true,false,13,4,[9],[8]⟩,
  ⟨true,false,14,18,[13],[19]⟩,
  ⟨true,false,14,18,[13],[19]⟩,
  ⟨true,false,14,18,[13],[19]⟩,
  ⟨true,false,14,18,[13],[19]⟩,
  ⟨true,false,14,18,[13],[19]⟩,
  ⟨true,false,14,18,[13],[19]⟩,
  ⟨true,false,14,18,[13],[19]⟩,
  ⟨true,false,14,18,[13],[19]⟩,
  ⟨true,false,13,4,[9],[8]⟩,
  ⟨true,false,9,10,[14, 15],[]⟩]

def select (j i : Signs) (b v : Bool) :=
  if b && v then routes (if min i j = 12 then 39 else if min i j = 14 then 40 else 41)
  else routes (if b then i.castLE (by decide) else j.castLE (by decide))

def equalRows (s t : Side) := s.p.1 == t.p.1 && s.q.1 == t.q.1

def crossing (s t : Side) (r : Route Idx) := check (one s) (two s) (one t) (two t) r

def verifyRoute (j i : Signs) (b v : Bool) :=
  let x := side j b
  let y := side i v
  let r := select j i b v
  equalRows x y || crossing x y r || crossing y x r

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem routes_valid : ∀ (j i : Signs), j ≠ 5 → mark j = mark i →
    ∀ b v, verifyRoute j i b v = true := by decide +kernel

theorem equality {p q : Drawing50} {j i : Signs} {b v : Bool}
    (g : duo p q = graph j b) (h : equalRows (side j b) (side i v) = true) :
    graph j b = graph i v := by
  have s := represents.mp g
  simp only [equalRows,Bool.and_eq_true,beq_iff_eq] at h
  refine g.symm.trans (represents.mpr ?_)
  unfold one two row
  rw [←h.1,←h.2]
  exact s

theorem exception {p q u t : Drawing50} {j i : Signs} {b v : Bool}
    (g : duo p q = graph j b) (h : duo u t = graph i v) (m : mark j = mark i)
    (d : graph i v ≠ graph j b) (n : ¬ (Bridge p q u t ∨ Bridge u t p q)) : j = 5 := by
  by_contra ne
  have e := routes_valid j i ne m b v
  simp only [verifyRoute,Bool.or_eq_true] at e
  rcases e with (f|f)|f
  · exact d (equality g f).symm
  · exact n (.inl (check_ok (represents.mp g) (represents.mp h) f))
  exact n (.inr (check_ok (represents.mp h) (represents.mp g) f))

assert_kernel_only exception
end
end TetraStereo.Clar.Patch50.Rigidity
