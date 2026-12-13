import Mathlib.Data.Finset.Prod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TetraStereo.KernelOnly

/-! # Linear evaluations along a walk

A prefix through index n has n steps. In characteristic two each sum
of adjacent labels is the direction of a step. For any field the same
argument works with these adjacent sums. One equation tests each zero
step, and one compares each consecutive pair of occurrences of a
nonzero direction. Each position occurs in at most four such equations.
-/

namespace TetraStereo.Combinatorics.ContactWalk

open Finset

variable {V W K : Type*} {n : ℕ}

def step [Add V] (x : ℕ → V) (i : ℕ) := x (i+1) + x i

def Coherent [Zero V] [Zero W] (n : ℕ) (u : ℕ → V) (v : ℕ → W) : Prop :=
  (∀ i < n, u i = 0 → v i = 0) ∧
  ∀ i < n, ∀ j < n, u i = u j → v i = v j

section Linear

variable [Field K] [AddCommGroup V] [Module K V]

/-- Prescribe the values on any linearly independent set, even if
it does not span the ambient space. -/
private theorem prescribe {B : Set V} (ind : LinearIndependent K (fun d : B => d.val))
    (a : B → K) : ∃ f : V →ₗ[K] K, ∀ d : B, f d.val = a d := by
  let b := Module.Basis.span ind
  obtain ⟨f,hf⟩ := (b.constr K a).exists_extend
  refine ⟨f,fun d => ?_⟩
  have eq := LinearMap.congr_fun hf (b d)
  rw [LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.constr_basis] at eq
  simpa only [b,Module.Basis.span_apply] using eq

/-- Values along the walk through index n come from one linear form
if and only if adjacent sums agree along each direction and vanish
at zero steps. Entries beyond n are irrelevant. -/
theorem evaluation_iff {B : Set V} (ind : LinearIndependent K (fun d : B => d.val))
    {x : ℕ → V} {w : ℕ → K} (x0 : x 0 = 0) (w0 : w 0 = 0)
    (dirs : ∀ i < n, step x i ≠ 0 → step x i ∈ B) :
    (∃ f : V →ₗ[K] K, ∀ i ≤ n, f (x i) = w i) ↔ Coherent n (step x) (step w) := by
  classical
  constructor
  · rintro ⟨f,hf⟩
    have h (i) (hi : i < n) : step w i = f (step x i) := by
      rw [step,step,map_add,hf _ hi,hf _ hi.le]
    exact ⟨fun i hi z => by rw [h i hi,z,map_zero],
      fun i hi j hj eq => by rw [h i hi,h j hj,eq]⟩
  · rintro ⟨zero,same⟩
    let a := fun d : B =>
      if h : ∃ j < n, step x j = d.val then step w h.choose else 0
    obtain ⟨f,hf⟩ := prescribe ind a
    have h (i) (hi : i < n) : f (step x i) = step w i := by
      by_cases z : step x i = 0
      · rw [z,map_zero,zero i hi z]
      let d : B := ⟨step x i, dirs i hi z⟩
      have seen : ∃ j < n, step x j = d.val := ⟨i,hi,rfl⟩
      change f d.val = _
      rw [hf, show a d = step w seen.choose from dif_pos seen]
      exact same _ seen.choose_spec.1 _ hi seen.choose_spec.2
    refine ⟨f,fun i hi => ?_⟩
    induction i with
    | zero => rw [x0,w0,map_zero]
    | succ i ih =>
      have eq := h i hi
      rw [step,step,map_add,ih (by omega)] at eq
      exact add_right_cancel eq

end Linear

section Tests

variable [Zero V] [Zero W] {u : ℕ → V} {v : ℕ → W}

/-- A diagonal pair tests a zero step. A strict pair compares consecutive
occurrences of one nonzero direction. -/
def Link (u : ℕ → V) (i j : ℕ) : Prop :=
  (i = j ∧ u i = 0) ∨
  (i < j ∧ u i ≠ 0 ∧ u i = u j ∧ ∀ k, i < k → k < j → u k ≠ u i)

noncomputable def checks (n : ℕ) (u : ℕ → V) : Finset (ℕ × ℕ) := by
  classical
  exact ((range n) ×ˢ (range n)).filter fun p => Link u p.1 p.2

def Test (v : ℕ → W) (p : ℕ × ℕ) : Prop :=
  if p.1 = p.2 then v p.1 = 0 else v p.1 = v p.2

private theorem membership {i j : ℕ} :
    (i,j) ∈ checks n u ↔ i < n ∧ j < n ∧ Link u i j := by
  classical
  simp [checks, and_assoc]

private theorem chain (test : ∀ p ∈ checks n u, Test v p)
    (d : ℕ) (i j : ℕ) (gap : j - i = d) (le : i ≤ j) (hj : j < n)
    (nz : u i ≠ 0) (eq : u i = u j) : v i = v j := by
  induction d using Nat.strong_induction_on generalizing i j with
  | h d ih =>
    by_cases he : i = j
    · rw [he]
    by_cases between : ∃ k, i < k ∧ k < j ∧ u k = u i
    · obtain ⟨k,ik,kj,hk⟩ := between
      exact (ih (k-i) (by omega) i k rfl ik.le (by omega) nz hk.symm).trans
        (ih (j-k) (by omega) k j rfl kj.le hj (hk.symm ▸ nz) (hk.trans eq))
    · have link : Link u i j := Or.inr ⟨by omega,nz,eq,fun k ik kj hk =>
        between ⟨k,ik,kj,hk⟩⟩
      exact (if_neg he : Test v (i,j) = _).mp (test _ (membership.mpr ⟨by omega,hj,link⟩))

/-- Comparing consecutive occurrences suffices for all equalities. -/
theorem checks_iff :
    (∀ p ∈ checks n u, Test v p) ↔ Coherent n u v := by
  constructor
  · intro test
    have zero (i : ℕ) (hi : i < n) (hz : u i = 0) : v i = 0 := by
      have h := test (i,i) (membership.mpr ⟨hi,hi,.inl ⟨rfl,hz⟩⟩)
      simpa [Test] using h
    refine ⟨zero,fun i hi j hj eq => ?_⟩
    by_cases z : u i = 0
    · rw [zero _ hi z,zero _ hj (eq.symm.trans z)]
    rcases le_total i j with le | le
    · exact chain test _ i j rfl le hj z eq
    · exact (chain test _ j i rfl le hi (eq ▸ z) eq.symm).symm
  · rintro ⟨zero,same⟩ ⟨i,j⟩ h
    obtain ⟨hi,hj,link⟩ := membership.mp h
    rcases link with ⟨rfl,hz⟩ | ⟨lt,_,eq,_⟩
    · simpa [Test] using zero _ hi hz
    · simpa [Test,lt.ne] using same i hi j hj eq

private theorem next_unique {i j k : ℕ} (ij : Link u i j) (ik : Link u i k) : j = k := by
  rcases ij with ⟨rfl,h⟩ | ⟨ij,nz,eq,skip⟩ <;>
    rcases ik with ⟨rfl,g⟩ | ⟨ik,ne,eq',skip'⟩
  · rfl
  · contradiction
  · contradiction
  · rcases lt_trichotomy j k with lt | eq | gt
    · exact (skip' j ij lt eq.symm).elim
    · exact eq
    · exact (skip k ik gt eq'.symm).elim

private theorem prev_unique {i j k : ℕ} (ik : Link u i k) (jk : Link u j k) : i = j := by
  rcases ik with ⟨rfl,h⟩ | ⟨ik,nz,eq,skip⟩ <;>
    rcases jk with ⟨rfl,g⟩ | ⟨jk,ne,eq',skip'⟩
  · rfl
  · exact (ne (eq'.trans h)).elim
  · exact (nz (eq.trans g)).elim
  · rcases lt_trichotomy i j with lt | h | gt
    · exact (skip j lt jk (eq'.trans eq.symm)).elim
    · exact h
    · exact (skip' i gt ik (eq.trans eq'.symm)).elim

noncomputable def usesStep (n : ℕ) (u : ℕ → V) (i : ℕ) :=
  (checks n u).filter fun p => p.1 = i ∨ p.2 = i

private theorem step_bound (n : ℕ) (u : ℕ → V) (i : ℕ) :
    (usesStep n u i).card ≤ 2 := by
  let A := (checks n u).filter fun p => p.1 = i
  let B := (checks n u).filter fun p => p.2 = i
  have ha : A.card ≤ 1 := by
    apply card_le_one.mpr
    rintro ⟨a,b⟩ h ⟨c,d⟩ h'
    obtain ⟨ab,ha⟩ := mem_filter.mp h
    obtain ⟨cd,hc⟩ := mem_filter.mp h'
    have eq : a = c := ha.trans hc.symm
    subst c
    exact Prod.ext rfl (next_unique (membership.mp ab).2.2 (membership.mp cd).2.2)
  have hb : B.card ≤ 1 := by
    apply card_le_one.mpr
    rintro ⟨a,b⟩ h ⟨c,d⟩ h'
    obtain ⟨ab,hb⟩ := mem_filter.mp h
    obtain ⟨cd,hd⟩ := mem_filter.mp h'
    have eq : b = d := hb.trans hd.symm
    subst d
    exact Prod.ext (prev_unique (membership.mp ab).2.2 (membership.mp cd).2.2) rfl
  have sub : usesStep n u i ⊆ A ∪ B := by
    intro p hp
    obtain ⟨h,e|e⟩ := mem_filter.mp hp
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨h,e⟩))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨h,e⟩))
  exact (card_le_card sub).trans ((card_union_le A B).trans (Nat.add_le_add ha hb))

/-- Position k occurs only at step k or step k-1. Count each row once,
including rows in which repeated terms might cancel. -/
noncomputable def touches (n : ℕ) (u : ℕ → V) (k : ℕ) :=
  (checks n u).filter fun p => p.1 = k ∨ p.1 + 1 = k ∨ p.2 = k ∨ p.2 + 1 = k

theorem load_bound (n : ℕ) (u : ℕ → V) (k : ℕ) : (touches n u k).card ≤ 4 := by
  have sub : touches n u k ⊆ usesStep n u k ∪ usesStep n u (k-1) := by
    intro p hp
    obtain ⟨h,e⟩ := mem_filter.mp hp
    apply mem_union.mpr
    by_cases eq : p.1 = k ∨ p.2 = k
    · exact .inl (mem_filter.mpr ⟨h,eq⟩)
    · exact .inr (mem_filter.mpr ⟨h,by omega⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (step_bound _ _ _) (step_bound _ _ _)))

end Tests

/-- The concrete equations of load at most four describe precisely
the evaluation words with the prescribed zero at the starting point. -/
theorem walk_iff [Field K] [AddCommGroup V] [Module K V]
    {B : Set V} (ind : LinearIndependent K (fun d : B => d.val))
    {x : ℕ → V} {w : ℕ → K} (x0 : x 0 = 0) (w0 : w 0 = 0)
    (dirs : ∀ i < n, step x i ≠ 0 → step x i ∈ B) :
    (∃ f : V →ₗ[K] K, ∀ i ≤ n, f (x i) = w i) ↔
      ∀ p ∈ checks n (step x), Test (step w) p :=
  (evaluation_iff ind x0 w0 dirs).trans checks_iff.symm

assert_kernel_only TetraStereo.Combinatorics.ContactWalk.evaluation_iff
assert_kernel_only TetraStereo.Combinatorics.ContactWalk.checks_iff
assert_kernel_only TetraStereo.Combinatorics.ContactWalk.load_bound
assert_kernel_only TetraStereo.Combinatorics.ContactWalk.walk_iff

end TetraStereo.Combinatorics.ContactWalk
