import TetraStereo.Combinatorics.UniversalMolClarXYZHistogram
import TetraStereo.Combinatorics.UniversalMolClarConvex
import TetraStereo.Combinatorics.UniversalMolClarSolid

/-! # Horizontal and vertical charts of a linear acene -/
namespace TetraStereo.Clar.Acene
open Finset Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
abbrev Rail (h : ℕ) := Fin (h+1)
abbrev Index (h : ℕ) := Rail h ⊕ Fin h
variable {h : ℕ} {i j k : Fin (h+1)} {b : Fin h}

def A (j : Rail h) : Index h := .inl j
def C (i : Fin h) : Index h := .inr i

def rowR : Index h → Point := Sum.elim (fun j => (j.val,0)) (fun i => (i.val,1))
def rowL : Index h → Point := Sum.elim (fun j => (j.val,1)) (fun i => ((i.val : ℤ) + 1,0))
def graph (h : ℕ) (r l : Index h) := Neighbor (rowL l) (rowR r)
def horizontal (h : ℕ) : Chart (graph h) where
  R := rowR
  L := rowL
  ri := by rintro (a|a) (b|b) <;> simp [rowR,Fin.ext_iff]
  li := by rintro (a|a) (b|b) <;> simp [rowL,Fin.ext_iff]
  near _ _ := id

def swap (p : Point) : Point := (p.2,p.1)
def vertical (h : ℕ) : Chart (graph h) where
  R := swap ∘ rowR
  L := swap ∘ rowL
  ri := (show Function.Injective swap from Prod.swap_injective).comp (horizontal h).ri
  li := (show Function.Injective swap from Prod.swap_injective).comp (horizontal h).li
  near r l e := by
    simp only [graph,Neighbor,Function.comp_apply,swap] at e ⊢
    tauto

@[simp] theorem rowR_A (j : Rail h) : rowR (A j) = ((j.val : ℤ),0) := rfl
@[simp] theorem rowR_C (i : Fin h) : rowR (C i) = ((i.val : ℤ),1) := rfl
@[simp] theorem rowL_A (j : Rail h) : rowL (A j) = ((j.val : ℤ),1) := rfl
@[simp] theorem rowL_C (i : Fin h) : rowL (C i) = ((i.val : ℤ) + 1,0) := rfl

theorem rung (j : Rail h) : graph h (A j) (A j) := .inr (.inr ⟨rfl,rfl⟩)
theorem wing (i : Fin h) (j : Rail h) (e : j = i.castSucc ∨ j = i.succ) :
    graph h (C i) (A j) ∧ graph h (A j) (C i) := by
  rcases e with rfl|rfl <;> simp [graph,Neighbor]

assert_kernel_only horizontal
assert_kernel_only vertical
assert_kernel_only wing
end
end TetraStereo.Clar.Acene
