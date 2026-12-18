import TetraStereo.Combinatorics.UniversalMolClarParityMirror

/-! # Signed cubical colorings and opposite halves of a cocycle

The signed labels of a cell are consistent if one absolute
label never occurs with opposite signs there. For a selector
we only need one label in the cell, chosen from the set of
labels independently of signs.
-/
namespace TetraStereo.Clar.Six.Fan
open Finset Parity
open scoped Classical
noncomputable section

variable {J K : Type*} [Fintype K] {S : Finset J} {p x : Node J} {i : J}
abbrev Paint (J K : Type*) := Node J → K × Bool
variable {c : Paint J K}

def labels (c : Paint J K) (S : Finset J) (p : Node J) :=
  univ.filter (fun k => ∃ x, Vertex S p x ∧ (c x).1 = k)

theorem label_mem {k : K} :
    k ∈ labels c S p ↔ ∃ x, Vertex S p x ∧ (c x).1 = k :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem exists_label (c : Paint J K) (S : Finset J) (p : Node J) :
    ∃ k, k ∈ labels c S p :=
  ⟨_,label_mem.mpr ⟨p,bottom _ _,rfl⟩⟩

def pick (c : Paint J K) (S : Finset J) (p : Node J) :=
  Classical.choose (exists_label c S p)

theorem pick_mem : pick c S p ∈ labels c S p :=
  Classical.choose_spec (exists_label c S p)

theorem pick_eq {T : Finset J} {q : Node J} (e : labels c S p = labels c T q) :
    pick c S p = pick c T q := by
  unfold pick
  congr 1
  exact funext (fun i => propext (by rw [e]))

def tint (c : Paint J K) (S : Finset J) (p : Node J) :=
  decide (∃ x, Vertex S p x ∧ (c x).1 = pick c S p ∧ (c x).2 = true)

omit [Fintype K] in
def Proper (c : Paint J K) (S : Finset J) (p : Node J) :=
  ∀ x, Vertex S p x → ∀ y, Vertex S p y → (c x).1 = (c y).1 → (c x).2 = (c y).2

theorem tint_of (h : Proper c S p) (v : Vertex S p x) (e : (c x).1 = pick c S p) :
    tint c S p = (c x).2 := by
  unfold tint
  rw [Bool.eq_iff_iff,decide_eq_true_eq]
  exact ⟨fun ⟨y,w,t,s⟩ => (h x v y w (e.trans t.symm)).trans s,fun t => ⟨_,v,e,t⟩⟩

omit [Fintype K] in
theorem Proper.low (h : Proper c S p) (i : J) : Proper c (S.erase i) p :=
  fun x v y w => h x v.low y w.low

omit [Fintype K] in
theorem Proper.high (h : Proper c S p) (u : i ∈ S) : Proper c (S.erase i) (up p i) :=
  fun x v y w => h x (v.high u) y (w.high u)

assert_kernel_only tint_of
end
end TetraStereo.Clar.Six.Fan
