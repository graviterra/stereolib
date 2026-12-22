import TetraStereo.Gaussian.ScalarMatch
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Graviterra — the geometric budget in the lifting theorem

We work with predicates on finite lists of vectors, with one coordinate
distinguished by Option.none. A test on any number of candidate vectors can
share one tuple of parameters and one origin. Rank-nullity charges all the
positive vertical deficits to those shared coordinates, exactly once.

All rank requirements are local to the indicated distinguished predicates.
No rank-nullity is required of arbitrary subspaces of the vector model.
-/

noncomputable section
namespace Graviterra.ScalarWitness

open Set Function Cardinal
open scoped Cardinal

variable {I J V : Type} {κ : Cardinal.{0}}

/-- Adjoin a common last coordinate to the parameter list. -/
def plug (u : I → V) (t : V) : Option I → V
  | none => t
  | some i => u i

/-- Product of unary predicates, indexed by arbitrary finite coordinates. -/
def box (K : J → Set V) : Set (J → V) := {v | ∀ j, v j ∈ K j}

variable [AddCommGroup V]

def vert (P : Set (Option I → V)) : Set V := {v | plug 0 v ∈ P}

/-- The first block contains the common parameters and the origin b.
The second contains the independently chosen displacements t_j. -/
def probe (K : Set V) (Q : J → Set (Option I → V)) : Set (Option I ⊕ J → V) :=
  {z | ∀ j, z (.inr j) ∈ K ∧
    plug (fun i => z (.inl (some i))) (z (.inl none) + z (.inr j)) ∈ Q j}

def left (P : Set (I ⊕ J → V)) : Set (I → V) :=
  (fun z => z ∘ Sum.inl) '' P

def right (P : Set (I ⊕ J → V)) : Set (J → V) :=
  (fun z => z ∘ Sum.inr) '' P

def kernel (P : Set (I ⊕ J → V)) : Set (J → V) :=
  {v | Sum.elim (0 : I → V) v ∈ P}

theorem exact_kernel (K : Set V) (Q : J → Set (Option I → V)) :
    kernel (probe K Q) = box (fun j => K ∩ vert (Q j)) := by
  ext v
  simp [kernel, probe, box, vert, Set.mem_inter_iff]
  rfl

/-- Unary and finite-arity distinguished spaces, normalized ranks and
independent readouts. Products and projections only involve finite sorts. -/
structure Geometry (V : Type) [AddCommGroup V] (κ : Cardinal.{0}) where
  unary : Set V → Prop
  label : {I : Type} → Set (I → V) → Prop
  r : Set V → ℝ
  d : {I : Type} → Set (I → V) → ℝ
  strict : ∀ {K L}, unary K → unary L → K ⊆ L → K ≠ L → r K < r L
  meet : ∀ {K L}, unary K → unary L → unary (K ∩ L)
  infs : ∀ (A : Set (Set V)), (∀ L ∈ A, unary L) → unary (⋂₀ A)
  full : ∀ {I : Type} [Fintype I], label (univ : Set (I → V))
  vertical : ∀ {I : Type} [Fintype I] {P : Set (Option I → V)}, label P → unary (vert P)
  probe_ok : ∀ {I J : Type} [Fintype I] [Fintype J] {K : Set V}
    {Q : J → Set (Option I → V)}, unary K → (∀ j, label (Q j)) → label (probe K Q)
  projection : ∀ {I J : Type} [Fintype I] [Fintype J] {P : Set (I ⊕ J → V)},
    label P → label (right P)
  product : ∀ {J : Type} [Fintype J] (K : J → Set V), (∀ j, unary (K j)) →
    d (box K) = ∑ j, r (K j)
  nullity : ∀ {I J : Type} [Fintype I] [Fintype J] {P : Set (I ⊕ J → V)},
    label P → d P = d (left P) + d (kernel P)
  mass : ∀ {I J : Type} [Fintype I] [Fintype J] {P : Set (I ⊕ J → V)},
    label P → d (left P) ≤ (Fintype.card I : ℝ)
  contract : ∀ {I J : Type} [Fintype I] [Fintype J] {P : Set (I ⊕ J → V)},
    label P → d (right P) ≤ d P
  rich : ∀ {K}, unary K → ∃ v : κ.ord.ToType → V, (∀ i, v i ∈ K) ∧
    ∀ {J : Type} [Fintype J] (f : J → κ.ord.ToType), Injective f →
      ∀ {P : Set (J → V)}, label P → v ∘ f ∈ P → box (fun _ : J => K) ⊆ P

variable (G : Geometry V κ) {K : Set V} {v : κ.ord.ToType → V}

def Reads (G : Geometry V κ) (K : Set V) (v : κ.ord.ToType → V) : Prop :=
  (∀ i, v i ∈ K) ∧ ∀ {J : Type} [Fintype J] (f : J → κ.ord.ToType), Injective f →
    ∀ {P : Set (J → V)}, G.label P → v ∘ f ∈ P → box (fun _ : J => K) ⊆ P

theorem full_image [Fintype I] [Fintype J] (hK : G.unary K) (hv : Reads G K v)
    (f : J → κ.ord.ToType) (hf : Injective f) (Q : J → Set (Option I → V))
    (hq : ∀ j, G.label (Q j)) (u : I → V) (b : V)
    (hh : ∀ j, plug u (b + v (f j)) ∈ Q j) :
    right (probe K Q) = box (fun _ : J => K) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact fun j => (hz j).1
  · apply hv.2 f hf (G.projection (G.probe_ok hK hq))
    refine ⟨Sum.elim (plug u b) (v ∘ f), ?_, rfl⟩
    exact fun j => ⟨hv.1 _, hh j⟩

theorem budget [Fintype I] [Fintype J] (hK : G.unary K) (hv : Reads G K v)
    (f : J → κ.ord.ToType) (hf : Injective f) (Q : J → Set (Option I → V))
    (hq : ∀ j, G.label (Q j)) (u : I → V) (b : V)
    (hh : ∀ j, plug u (b + v (f j)) ∈ Q j) :
    ∑ j, (G.r K - G.r (K ∩ vert (Q j))) ≤ (Fintype.card I : ℝ) + 1 := by
  have hp := G.probe_ok hK hq
  have h := (G.contract hp).trans_eq (G.nullity hp)
  rw [full_image G hK hv f hf Q hq u b hh, exact_kernel, G.product _ (fun _ => hK),
      G.product _ (fun j => G.meet hK (G.vertical (hq j)))] at h
  have hm := G.mass hp
  rw [Fintype.card_option, Nat.cast_add, Nat.cast_one] at hm
  rw [Finset.sum_sub_distrib]
  linarith only [h, hm]

/-- With an unbounded family of possible failures, select a single
witness per index. At a valid position use the full label at cost zero. -/
theorem charge [Fintype I] (hK : G.unary K) (hv : Reads G K v)
    (u : I → V) (b : V) (pass : κ.ord.ToType → Prop)
    (reject : ∀ i, ¬pass i → ∃ Q : Set (Option I → V),
      G.label Q ∧ plug u (b + v i) ∈ Q ∧ ¬ K ⊆ vert Q) :
    ∃ d : κ.ord.ToType → ℝ, (0 ≤ d) ∧ (∀ i, d i = 0 → pass i) ∧
      ∀ s : Finset κ.ord.ToType, ∑ i ∈ s, d i ≤ (Fintype.card I : ℝ) + 1 := by
  classical
  have exists_q (i : κ.ord.ToType) : ∃ Q : Set (Option I → V),
      G.label Q ∧ plug u (b + v i) ∈ Q ∧ (¬pass i → ¬ K ⊆ vert Q) := by
    by_cases h : pass i
    · exact ⟨univ, G.full, mem_univ _, fun h' => (h' h).elim⟩
    obtain ⟨Q,hq,hv',hn⟩ := reject i h
    exact ⟨Q,hq,hv',fun _ => hn⟩
  choose Q hq hm hn using exists_q
  let d := fun i => G.r K - G.r (K ∩ vert (Q i))
  have pos (i) (hne : K ∩ vert (Q i) ≠ K) : 0 < d i :=
    sub_pos.mpr (G.strict (G.meet hK (G.vertical (hq i))) hK inter_subset_left hne)
  refine ⟨d, ?_, ?_, ?_⟩
  · intro i
    by_cases h : K ∩ vert (Q i) = K
    · simp [d, h]
    exact (pos i h).le
  · intro i hi
    by_contra h
    apply (pos i _).ne' hi
    intro he
    exact hn i h (he ▸ inter_subset_right)
  intro s
  have h := budget (J := ↥s) (I := I) G hK hv (fun i : s => i.val) Subtype.val_injective
    (fun i : s => Q i.val) (fun i : s => hq i.val) u b (fun i : s => hm i.val)
  rw [← Finset.sum_attach s d]
  exact h

#print axioms charge
#print axioms exact_kernel
#print axioms full_image
#print axioms budget

end Graviterra.ScalarWitness
