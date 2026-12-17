import TetraStereo.Combinatorics.UniversalMolResonanceIsolate

/-!
# Signed independence on two-degenerate bipartite graphs

Every induced subgraph meeting both sides must have a vertex of degree
at most two. This criterion can be checked on the graph before the
perfect matchings are known. It holds in particular on connected
subcubic graphs with a degree deficit anywhere, including finite fused
benzenoids with at least one peripheral degree-two site.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Isolate
open Equiv Finset
variable {I : Type*} [DecidableEq I] (E : I → I → Prop) [DecidableRel E]

def Sparse := ∀ r l : Finset I, r.Nonempty → l.Nonempty →
  (∃ i ∈ r, (l.filter (E i)).card ≤ 2) ∨
  (∃ j ∈ l, (r.filter fun i => E i j).card ≤ 2)

private theorem spare {x : I} {s : Finset I} (hx : x ∈ s) (small : s.card ≤ 2) :
    ∃ y : I, ∀ j ∈ s, j ≠ x → j = y := by
  have h : (s.erase x).card ≤ 1 := by rw [card_erase_of_mem hx]; omega
  by_cases h' : (s.erase x).Nonempty
  · obtain ⟨y,hy⟩ := h'
    exact ⟨y,fun j hj ne => card_le_one.mp h _ (mem_erase.mpr ⟨ne,hj⟩) _ hy⟩
  exact ⟨x,fun j hj ne => (h' ⟨j,mem_erase.mpr ⟨ne,hj⟩⟩).elim⟩

theorem peelable (h : Sparse E) (P : Perm I) (ok : Allowed E P) :
    Peelable (contract E P) := by
  intro s hs
  let r := s.map P.symm.toEmbedding
  have mem (i : I) : i ∈ r ↔ P i ∈ s := by simp [r]
  rcases h r s hs.map hs with ⟨i,hi,small⟩ | ⟨j,hj,small⟩
  · have hm := (mem i).mp hi
    obtain ⟨y,hy⟩ := spare (mem_filter.mpr ⟨hm,ok i⟩) small
    refine ⟨P i,hm,y,Or.inl ?_⟩
    exact fun w hw ne e => hy w (mem_filter.mpr ⟨hw,by simpa [contract] using e⟩) ne
  have hm : P.symm j ∈ r := (mem _).mpr (by simpa using hj)
  obtain ⟨y,hy⟩ := spare (mem_filter.mpr ⟨hm,contract_allowed E P ok j⟩) small
  refine ⟨j,hj,P y,Or.inr ?_⟩
  intro w hw ne e
  have hw' : P.symm w ∈ r := (mem _).mpr (by simpa using hw)
  have eq := hy _ (mem_filter.mpr ⟨hw',e⟩) (P.symm.injective.ne ne)
  exact (P.apply_symm_apply w).symm.trans (congrArg P eq)

variable [Fintype I]

/-- A cut closed under every allowed edge, in both directions, is the
whole graph whenever it meets both sides. This is the connectivity
condition needed for graphs admitting a perfect matching. -/
def NoCut := ∀ r l : Finset I, r.Nonempty → l.Nonempty →
  (∀ i j, E i j → (i ∈ r ↔ j ∈ l)) → r = univ ∧ l = univ

def Subcubic :=
  (∀ i, (univ.filter (E i)).card ≤ 3) ∧
  (∀ j, (univ.filter fun i => E i j).card ≤ 3)

def Deficit :=
  (∃ i, (univ.filter (E i)).card ≤ 2) ∨
  (∃ j, (univ.filter fun i => E i j).card ≤ 2)

omit [DecidableEq I] in
private theorem saturated (s : Finset I) (p : I → Prop) [DecidablePred p]
    (hi : (univ.filter p).card ≤ 3) (lo : ¬ (s.filter p).card ≤ 2)
    (x : I) (hx : p x) : x ∈ s := by
  have eq := eq_of_subset_of_card_le (filter_subset_filter p (subset_univ s))
    (show (univ.filter p).card ≤ (s.filter p).card by omega)
  exact (mem_filter.mp (eq.symm ▸ (mem_filter.mpr ⟨mem_univ x,hx⟩ : x ∈ univ.filter p) :
    x ∈ s.filter p)).1

omit [DecidableEq I] in
theorem sparse (connected : NoCut E) (degree : Subcubic E) (low : Deficit E) : Sparse E := by
  intro r l hr hl
  by_contra h
  have out (i : I) (hi : i ∈ r) : ¬ (l.filter (E i)).card ≤ 2 :=
    fun u => h (.inl ⟨i,hi,u⟩)
  have inc (j : I) (hj : j ∈ l) : ¬ (r.filter fun i => E i j).card ≤ 2 :=
    fun u => h (.inr ⟨j,hj,u⟩)
  have closed (i j : I) (e : E i j) : i ∈ r ↔ j ∈ l :=
    ⟨fun hi => saturated l (E i) (degree.1 i) (out i hi) j e,
      fun hj => saturated r (fun k => E k j) (degree.2 j) (inc j hj) i e⟩
  obtain ⟨rfl,rfl⟩ := connected r l hr hl closed
  rcases low with ⟨i,hi⟩ | ⟨j,hj⟩
  · exact out i (mem_univ _) hi
  exact inc j (mem_univ _) hj

omit [DecidableEq I] in
/-- Ranks certify two-degeneracy without enumerating induced subgraphs.
Equal ranks are allowed, and each vertex counts neighbours of equal
or greater rank. -/
theorem of_ranks (a b : I → ℕ)
    (out : ∀ i, (univ.filter fun j => E i j ∧ a i ≤ b j).card ≤ 2)
    (inc : ∀ j, (univ.filter fun i => E i j ∧ b j ≤ a i).card ≤ 2) :
    Sparse E := by
  intro r l hr hl
  obtain ⟨i,hi,ir⟩ := r.exists_min_image a hr
  obtain ⟨j,hj,jl⟩ := l.exists_min_image b hl
  rcases le_total (a i) (b j) with h|h
  · refine Or.inl ⟨i,hi,le_trans (card_le_card ?_) (out i)⟩
    intro y hy
    obtain ⟨m,e⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_univ _,e,h.trans (jl y m)⟩
  refine Or.inr ⟨j,hj,le_trans (card_le_card ?_) (inc j)⟩
  intro x hx
  obtain ⟨m,e⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_univ _,e,h.trans (ir x m)⟩

theorem signed_unique (h : Sparse E) {T : Type*} [Fintype T] (P : T → Perm I)
    (allowed : ∀ t, Allowed E (P t)) (inj : Function.Injective P) (a b : T → ℝ)
    (same : ∀ z w, (∑ u, a u * amp (P u) z w) = ∑ u, b u * amp (P u) z w) :
    a = b :=
  unique E P allowed inj (fun t => peelable E h _ (allowed t)) a b same

assert_kernel_only peelable
assert_kernel_only sparse
assert_kernel_only of_ranks
assert_kernel_only signed_unique
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Isolate
