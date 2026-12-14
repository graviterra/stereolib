import TetraStereo.Combinatorics.ContactCircuitRank
import TetraStereo.Combinatorics.ContactPuncturedProduct
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Subset scores and the parity obstruction at an ordinary center

The edge law uses a single color coordinate. A nonzero offset makes
nested labels impossible. A second obstruction comes from the failure of
three prescribed color differences to sum to zero. A face moment connects the obstruction to an exact
deletion. Path counts, coefficient extraction and variance arithmetic
give additional conditions when one step fills its binary coset.
-/

namespace TetraStereo.Combinatorics.ContactMarkerGraph

open Finset ContactCircuitRank
open scoped Classical
noncomputable section

variable {A B G C H : Type*} [AddCommGroup G] [AddCommGroup C]

/-- An ordinary vertex with a prescribed set of outgoing labels.
Every proper nonempty label changes the color by an additive part
and the same offset. This works for any number of heavy arms. -/
theorem label_antichain (score : A → G) (color : A → C) (w : H → G) (b : H → C)
    (offset : C) (nz : offset ≠ 0) (base : A) (pool : Finset H)
    (law : ∀ (u v : A) (D : Finset H), D.Nonempty → D ⊂ pool →
      score v - score u = ∑ i ∈ D, w i →
      color v - color u = (∑ i ∈ D, b i) + offset)
    (labels : Set (Finset H))
    (occurs : ∀ D ∈ labels, D.Nonempty ∧ D ⊂ pool ∧
      ∃ v, score v - score base = ∑ i ∈ D, w i) :
    IsAntichain (· ⊆ ·) labels := by
  intro D hD E hE ne sub
  obtain ⟨d, dp, u, hu⟩ := occurs D hD
  obtain ⟨e, ep, v, hv⟩ := occurs E hE
  have diff : (E \ D).Nonempty := sdiff_nonempty.mpr (fun h => ne (Subset.antisymm sub h))
  have proper : E \ D ⊂ pool := ⟨fun _ h => ep.1 (mem_sdiff.mp h).1,
    fun h => ep.2 (fun _ hi => (mem_sdiff.mp (h hi)).1)⟩
  have gap : score v - score u = ∑ i ∈ E \ D, w i := by
    apply add_right_cancel (b := score u - score base)
    rw [sub_add_sub_cancel, hv, hu, sum_sdiff sub]
  have cd := law base u D d dp hu
  have ce := law base v E e ep hv
  have cf := law u v (E \ D) diff proper gap
  have h := sub_add_sub_cancel (color v) (color u) (color base)
  rw [cf, cd, ce, ← sum_sdiff sub (f := b)] at h
  apply nz
  have he : ((∑ i ∈ E \ D, b i) + (∑ i ∈ D, b i) + offset) + offset =
      ((∑ i ∈ E \ D, b i) + (∑ i ∈ D, b i) + offset) + 0 := by
    rw [add_zero]
    exact Eq.trans (by abel) h
  exact add_left_cancel he

/-- Count the pinned solutions in two ways. A tied pair contributes
two orientations and removes exactly two vertices. -/
theorem graph_balance (vertices tied edges outside : ℕ)
    (cover : outside = vertices + 2 * tied)
    (count : outside = edges + 2 * tied) : edges = vertices := by
  omega

/-- In any ordering at least one vertex has two forward edges.
The same argument works within a component with at least as many edges
as vertices. Only the absence of an edge out of the last vertex matters. -/
theorem forward_pair [Fintype A] [Fintype B] (start : B → A) (last : A)
    (terminal : ∀ e, start e ≠ last) (many : Fintype.card A ≤ Fintype.card B) :
    ∃ e f, e ≠ f ∧ start e = start f := by
  by_contra! h
  have inj : Function.Injective start := by
    intro e f he
    exact Classical.byContradiction (fun ne => h e f ne he)
  have bij : Function.Bijective start :=
    (Fintype.bijective_iff_injective_and_card start).mpr
      ⟨inj,le_antisymm (Fintype.card_le_of_injective start inj) many⟩
  obtain ⟨e, he⟩ := bij.2 last
  exact terminal e he

/-- A score one signed marker away from a center. -/
def near (x z M : G) : Prop := x - z = M ∨ x - z = -M

/-- The one-bit part of the three cross-marker entries of the table. -/
structure Cross (score : A → G) (color : A → Bit) (X Y Z : G) : Prop where
  xy : ∀ z i j, near (score i) z X → near (score j) z Y → color i = color j
  yz : ∀ z j k, near (score j) z Y → near (score k) z Z → color j = color k
  xz : ∀ z i k, near (score i) z X → near (score k) z Z → color i ≠ color k

variable {score : A → G} {color : A → Bit} {X Y Z : G}

/-- The center need not be an ordinary score. -/
theorem no_three (table : Cross score color X Y Z) (z : G) (i j k : A)
    (hx : near (score i) z X) (hy : near (score j) z Y) (hz : near (score k) z Z) :
    False :=
  table.xz z i k hx hz ((table.xy z i j hx hy).trans (table.yz z j k hy hz))

/-- A representation of a sum or difference with Z avoiding its
singleton would give an X neighbor after toggling that singleton. -/
theorem no_puncture (table : Cross score color X Y Z)
    (everyY : ∀ a, ∃ j, near (score j) (score a) Y)
    (everyZ : ∀ a, ∃ k, near (score k) (score a) Z)
    (a v v' : A) (d : G) (step : score v' - score v = d)
    (entry : near (score v - score a) (-d) X) : False := by
  obtain ⟨j, hj⟩ := everyY a
  obtain ⟨k, hk⟩ := everyZ a
  have h : score v - score a - -d = score v' - score a := by rw [← step]; abel
  unfold near at entry
  rw [h] at entry
  exact no_three table (score a) v' j k entry hj hk

/-- A position in every maximal support forces the *exact* deletion,
given the nonvanishing face moment. The envelope hypothesis says each
support can be extended to include the position. -/
theorem exact_deletion [Fintype B] (s : B → Finset H) (V : Finset H) (i : H)
    (p q : B) (hpq : p ≠ q) (sp : s p = V) (sq : s q = V)
    (top : ∀ b, V ⊆ s b → b = p ∨ b = q)
    (envelope : ∀ b, ∃ c, s b ⊆ s c ∧ i ∈ s c)
    (f : B → ℤ) (total : ∑ b, f b = 0)
    (localize : ∀ b, f b ≠ 0 → V.erase i ⊆ s b)
    (matchPair : f p = f q) (nz : f p ≠ 0) :
    ∃ b, s b = V.erase i := by
  obtain ⟨b,hb,miss⟩ := face_witness s V i p q hpq top f total localize matchPair nz
  obtain ⟨c,hc,ic⟩ := envelope b
  have hv : V ⊆ s c := by
    intro x hx
    by_cases h : x = i
    · exact h.symm ▸ ic
    · exact hc (hb (mem_erase.mpr ⟨h,hx⟩))
  have sc : s c = V := (top c hv).elim (fun h => h ▸ sp) (fun h => h ▸ sq)
  rw [sc] at hc
  exact ⟨b, Subset.antisymm (fun x hx => mem_erase.mpr
    ⟨fun h => miss (h ▸ hx),hc hx⟩) hb⟩

/-- Count paths before normalizing by the size of the subset cube.
The two decompositions count outside solutions and untied vertices.
Each path vertex has an injective binary address within its path. -/
theorem path_counts {I : Type*} [Fintype I] (len : I → ℕ)
    (a b c d other isolated untied r : ℕ)
    (edges : ∑ i, len i = a + c)
    (cover : untied = a + b + 2*c + 2*d + other)
    (vertices : untied = (∑ i, (len i + 1)) + 2*(b+d) + isolated)
    (address : ∀ i, Fin (len i + 1) → (Fin r → Bit))
    (inj : ∀ i, Function.Injective (address i)) :
    c + other = b + Fintype.card I + isolated ∧
    a + c + Fintype.card I ≤ Fintype.card I * 2^r ∧
    (other < a + b + isolated → ∃ i, 2 ≤ len i) := by
  have count : ∑ i, (len i + 1) = a + c + Fintype.card I := by
    simp [sum_add_distrib, edges]
  have size (i : I) : len i + 1 ≤ 2^r := by
    simpa [Bit, ZMod.card] using Fintype.card_le_of_injective _ (inj i)
  refine ⟨by omega, ?_, ?_⟩
  · rw [← count]
    have h := sum_le_sum (s := (univ : Finset I)) (fun i _ => size i)
    simpa using h
  · intro small
    by_contra! h
    have h' : (∑ i, len i) ≤ ∑ _i : I, (1 : ℕ) :=
      sum_le_sum (fun i _ => by have := h i; omega)
    simp only [edges, sum_const, card_univ, smul_eq_mul, mul_one] at h'
    omega

section Counter

open ContactPuncturedProduct (Cube chi orthogonal)

variable {I R : Type*} [Fintype I] [Fintype B] [CommRing R]

private theorem weights (t u : Cube B) :
    ∑ x, (chi x t : R) * (chi x u : R) =
      if t = u then (Fintype.card (Cube B) : R) else 0 := by
  have h := congrArg (fun n : ℤ => (n : R)) (orthogonal t u)
  by_cases ht : t = u <;> simpa [ht] using h

/-- Extract a coefficient by averaging on a test space. The other
frequencies may repeat or restrict to zero. The factor of two lets
the identity work over a commutative ring without division. -/
theorem extract_coefficient (freq : I → Cube B) (c : I → R) (i : I)
    (nonzero : freq i ≠ 0) (unique : ∀ j, freq i = freq j → j = i)
    (F : Cube B → R)
    (score : ∀ x, 2 * F x = ∑ j, (1 - (chi x (freq j) : R)) * c j) :
    2 * (∑ x, (chi x (freq i) : R) * F x) = -(Fintype.card (Cube B) : R) * c i := by
  have cancel : (∑ x, (chi x (freq i) : R)) = 0 := by
    simpa [nonzero, chi, ContactPuncturedProduct.phase] using
      (weights (R := R) (freq i) 0)
  rw [mul_sum]
  simp_rw [mul_left_comm (2 : R) _ (F _), score, mul_sum, ← mul_assoc, mul_sub, mul_one]
  rw [sum_comm]
  simp_rw [← sum_mul, sum_sub_distrib, cancel, weights, zero_sub]
  rw [sum_eq_single i]
  · simp
  · intro j _ hj
    simp [show freq i ≠ freq j from fun h => hj (unique j h)]
  · simp

/-- After multiplying both variance bounds by 12 and clearing
the dyadic denominator, no excess form can remain. -/
theorem variance_gap (r d : ℕ)
    (bound : (4 : ℤ)^(r+d) - 1 ≤ (4^r - 1) * 4^d) : d = 0 := by
  rw [pow_add, sub_mul, one_mul] at bound
  have h : (4 : ℤ)^d ≤ 1 := by omega
  cases d with
  | zero => rfl
  | succ n =>
    rw [pow_succ] at h
    have hp : (0 : ℤ) < 4^n := by positivity
    omega

/-- Integer masses in the full-path case with the singleton
outside the first block. The later carries weigh less than w/3. -/
theorem other_mass (b c other paths isolated w tail : ℕ)
    (eqn : c + other = b + paths + isolated)
    (cover : paths + tail = w)
    (small : 3 * tail < w) (later : c ≤ tail) :
    3 * (b + isolated) + w < 3 * other := by
  omega

end Counter

end
end TetraStereo.Combinatorics.ContactMarkerGraph

assert_kernel_only TetraStereo.Combinatorics.ContactMarkerGraph.label_antichain
assert_kernel_only TetraStereo.Combinatorics.ContactMarkerGraph.graph_balance
assert_kernel_only TetraStereo.Combinatorics.ContactMarkerGraph.forward_pair
assert_kernel_only TetraStereo.Combinatorics.ContactMarkerGraph.no_three
assert_kernel_only TetraStereo.Combinatorics.ContactMarkerGraph.no_puncture
assert_kernel_only TetraStereo.Combinatorics.ContactMarkerGraph.exact_deletion
assert_kernel_only TetraStereo.Combinatorics.ContactMarkerGraph.path_counts
assert_kernel_only TetraStereo.Combinatorics.ContactMarkerGraph.extract_coefficient
assert_kernel_only TetraStereo.Combinatorics.ContactMarkerGraph.variance_gap
assert_kernel_only TetraStereo.Combinatorics.ContactMarkerGraph.other_mass
