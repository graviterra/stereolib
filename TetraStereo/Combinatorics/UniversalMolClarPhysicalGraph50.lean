import TetraStereo.Combinatorics.UniversalMolClarPhysicalScreen50

/-! # Exhaustive pair classification on the 50-spin patch

There are exactly 56 successful pairs among 1,225 choices. The
criterion is an intersection of seven tests for binary collisions,
and each survivor admits a panel of 39 outcomes of any X signs.
-/
namespace TetraStereo.Clar.Physical.Tile
open Finset Quantum Patch50
open scoped Classical
noncomputable section

variable {i j : Site}

theorem pair_ordered (u : number i < number j) :
    SufficientPair G.edge i j ↔ ∃ t, pairs t = (i,j) := by
  constructor
  · intro a
    exact screening i j u (fun t => forced (fun n => by rw [n] at u; exact lt_irrefl _ u) a (checked t))
  rintro ⟨t,e⟩
  have h := passed t
  rw [works,e] at h
  exact selected h

theorem swapped (i j : Site) : SufficientPair G.edge i j ↔ SufficientPair G.edge j i := by
  have e : xmask i j = xmask j i := by funext a; simp [xmask,or_comm]
  rw [SufficientPair,SufficientPair,e]

theorem criterion (h : i ≠ j) : SufficientPair G.edge i j ↔ survivesAll i j := by
  refine ⟨fun a t => forced h a (checked t),fun a => ?_⟩
  rcases (numbered.ne h).lt_or_gt with u|u
  · exact (pair_ordered u).mpr (screening i j u a)
  rw [swapped,pair_ordered u]
  exact screening j i u (fun t => ⟨(a t).1.symm,(a t).2.symm⟩)

theorem triangular (h : i ≠ j) (k : SufficientPair G.edge i j) :
    ∃ p, certify (pattern i j) p = true := by
  rcases (numbered.ne h).lt_or_gt with u|u
  · obtain ⟨t,e⟩ := (pair_ordered u).mp k
    have f := passed t
    rw [works,e] at f
    exact ⟨pivots t,f⟩
  obtain ⟨t,e⟩ := (pair_ordered u).mp ((swapped i j).mp k)
  have f := passed t
  rw [works,e] at f
  exact ⟨pivots t,by rw [pattern,Nat.or_comm];exact f⟩

def choices := univ.filter fun q : Site × Site => number q.1 < number q.2

def allowed := choices.filter fun q => SufficientPair G.edge q.1 q.2

theorem graph : allowed = univ.image pairs := by
  ext ⟨i,j⟩
  simp only [allowed,choices,mem_filter,mem_univ,true_and,mem_image]
  by_cases u : number i < number j
  · rw [and_iff_right u,pair_ordered u]
  refine ⟨fun t => False.elim (u t.1),?_⟩
  rintro ⟨t,e⟩
  have r := listed t
  rw [e] at r
  exact False.elim (u r)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem possibilities : choices.card = 1225 := by decide +kernel

theorem count : allowed.card = 56 := by
  rw [graph,card_image_of_injective _ unique,card_univ,Fintype.card_fin]

theorem full_conditional :
    (choices.filter fun q =>
      Probe.Comprehensive G.edge (fun _ : Unit => q.1) (fun _ => q.2)).card = 56 := by
  rw [←count]
  apply congrArg Finset.card
  apply filter_congr
  rintro ⟨i,j⟩ g
  have m : number i < number j := (mem_filter.mp g).2
  exact Probe.single_pair (show i ≠ j from fun e => m.ne (congrArg number e))

assert_kernel_only criterion
assert_kernel_only triangular
assert_kernel_only graph
assert_kernel_only possibilities
assert_kernel_only count
assert_kernel_only full_conditional
end
end TetraStereo.Clar.Physical.Tile
