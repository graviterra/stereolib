import TetraStereo.Combinatorics.UniversalRingNetworkGrid

/-!
# Strict separation certificates for the sixteen bars

Eight integer directions and their reverses suffice. Every pair of
distinct undirected bars admits a direction under which all comparisons
of distinct endpoints between the bars are strict in the same order.
Shared endpoints are the only allowed equalities.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Network.Grid
open HexagonStrip Filter Topology Set Flex Site

abbrev Normal := ℤ × ℤ × ℤ

private def normals : List Normal :=
  [(1,-1,0), (-1,1,0), (3,1,0), (-3,-1,0),
    (1,1,0), (-1,-1,0), (3,-1,0), (-3,1,0),
    (2,-1,-1), (-2,1,1), (2,-1,1), (-2,1,-1),
    (1,1,-1), (-1,-1,1), (1,1,1), (-1,-1,-1)]

private def score (n : Normal) : Site → ℤ
  | a => n.1
  | b => -n.1
  | c => 2 * n.2.1 + 8 * n.2.2
  | d => -2 * n.2.1 + 8 * n.2.2
  | u => 4 * n.1
  | r => -4 * n.1
  | v => 7 * n.2.1 + 8 * n.2.2
  | s => -7 * n.2.1 + 8 * n.2.2

private def precedes (n : Normal) (x y : Site) : Bool :=
  x == y || decide (score n x < score n y)

private def separates (i j k l : Site) (n : Normal) : Bool :=
  precedes n i k && precedes n i l && precedes n j k && precedes n j l

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
private theorem all_pairs :
    ∀ i j, Bond i j → ∀ k l, Bond k l →
      ¬(i = k ∧ j = l) → ¬(i = l ∧ j = k) →
      normals.any (separates i j k l) = true := by decide +kernel

noncomputable def shadow (n : Normal) (x : V) : ℝ :=
  n.1 * x 0 + n.2.1 * x 1 + n.2.2 * x 2

private theorem shadow_eq (n : Normal) (i : Site) : shadow n (base i) = score n i := by
  cases i <;> norm_num [shadow,base,score,Matrix.cons_val_two] <;> ring

private theorem strict {n : Normal} {i j : Site} (h : precedes n i j) :
    ∀ᶠ q : Site → V in 𝓝 base, i = j ∨ shadow n (q i) < shadow n (q j) := by
  simp only [precedes,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  rcases h with e|t
  · exact Eventually.of_forall fun _ => .inl e
  have ct (k : Site) : Continuous (fun q : Site → V => shadow n (q k)) := by
    unfold shadow
    fun_prop
  have hlt : shadow n (base i) < shadow n (base j) := by
    rw [shadow_eq,shadow_eq]
    exact_mod_cast t
  have ev : ∀ᶠ q : Site → V in 𝓝 base, shadow n (q i) < shadow n (q j) :=
    (isOpen_lt (ct i) (ct j)).mem_nhds hlt
  exact ev.mono fun _ e => .inr e

def Before (n : Normal) (q : Site → V) (i j : Site) :=
  i = j ∨ shadow n (q i) < shadow n (q j)

theorem separation_near :
    ∀ᶠ q : Site → V in 𝓝 base, ∀ i j, Bond i j → ∀ k l, Bond k l →
      ¬(i = k ∧ j = l) → ¬(i = l ∧ j = k) →
      ∃ n : Normal, Before n q i k ∧ Before n q i l ∧ Before n q j k ∧ Before n q j l := by
  simp only [eventually_all]
  intro i j h k l g e f
  obtain ⟨n,_,sep⟩ := List.any_eq_true.mp (all_pairs i j h k l g e f)
  simp only [separates,Bool.and_eq_true] at sep
  obtain ⟨⟨⟨ik,il⟩,jk⟩,jl⟩ := sep
  filter_upwards [strict ik,strict il,strict jk,strict jl] with q x y z w
  exact ⟨n,x,y,z,w⟩

assert_kernel_only separation_near

end TetraStereo.Combinatorics.RingBoundary.Network.Grid
