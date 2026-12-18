import TetraStereo.Combinatorics.UniversalMolClarLoopWords

/-! # Exactly two contributing configurations per transition

For two solutions the changed bits cancel in their pointwise
difference. The difference is constant on the spanning loop, so
one physical bit fixes the whole configuration.
-/
namespace TetraStereo.Clar.Circle
open Finset Quantum Inertia Letter
open scoped Classical ComplexConjugate
noncomputable section

theorem accept_eq {p : Row} {x : State} (h : accepts p x) (j : Site) :
    x (.inl (p j)) = !(x (.inr j)) := h j

theorem changed_eq {p : Row} {x : State} (h : accepts p (changed x)) (j : Site) :
    x (.inl (p j)) = !(if j = 9 ∨ j = 13 then !(x (.inr j)) else x (.inr j)) := h j

theorem unique_row (q : Bool) {x y : State}
    (hx : accepts P x) (hy : accepts P y)
    (fx : accepts (next q) (changed x)) (fy : accepts (next q) (changed y))
    (e : x (.inr 0) = y (.inr 0)) : x = y := by
  let z := fun i : Site => decide (x (.inl i) = y (.inl i))
  let w := fun i : Site => decide (x (.inr i) = y (.inr i))
  have a : Fits z w P := by
    intro j
    simp [z,w,accept_eq hx j,accept_eq hy j]
  have d : Fits z w (next q) := by
    intro j
    simp only [z,w,changed_eq fx j,changed_eq fy j]
    split <;> simp
  have m := common a d (path q) (index q) ⟨(connected q).1,(connected q).2.1⟩
  have f (j : Site) : x (.inr j) = y (.inr j) := by
    have t := m j
    rwa [(connected q).2.2,show w 0 = true by simp [w,e],show w j = _ from rfl,
      show w j = decide (x (.inr j) = y (.inr j)) from rfl,decide_eq_true_eq] at t
  funext j
  cases j with
  | inr i => exact f i
  | inl i =>
    obtain ⟨k,rfl⟩ := valid.1.1.2 i
    rw [accept_eq hx,accept_eq hy,f]

theorem enumerate (q : Bool) (x : State) :
    accepts P x ∧ accepts (next q) (changed x) ↔ ∃ a, witness q a = x := by
  constructor
  · rintro ⟨h,k⟩
    obtain ⟨u,v,w⟩ := checks q (x (.inr 0))
    exact ⟨_,unique_row q u h v k w⟩
  · rintro ⟨a,rfl⟩
    exact ⟨(checks q a).1,(checks q a).2.1⟩

theorem atom_eq (p : Row) (x : State) : atom p x = if accepts p x then 1 else 0 := by
  rw [atom,term]
  have h : Fits (pack x).1 (pack x).2 p ↔ accepts p x := Iff.rfl
  simp only [h]

theorem exclude (p r : Row) (e : p 9 = r 9) (x : State) :
    atom p x * atom r (changed x) = 0 := by
  rw [atom_eq,atom_eq]
  by_cases h : accepts p x
  · have n : ¬accepts r (changed x) := by
      intro k
      have l := accept_eq h 9
      rw [e,changed_eq k 9] at l
      simp at l
    rw [if_neg n,mul_zero]
  rw [if_neg h,zero_mul]

theorem two_terms {A : Type} [Fintype A] (f : A → ℂ) (g : Bool → A)
    (inj : Function.Injective g) (off : ∀ x, (¬∃ a, g a = x) → f x = 0) :
    ∑ x, f x = f (g false) + f (g true) := by
  rw [← sum_subset (subset_univ (univ.image g)) (fun x _ n =>
    off x (fun ⟨a,e⟩ => n (mem_image.mpr ⟨a,mem_univ _,e⟩))),
    sum_image inj.injOn,Fintype.sum_bool,add_comm]

theorem atom_real (p : Row) (x : State) : conj (atom p x) = atom p x := by
  rw [atom_eq]
  split <;> simp

theorem transition (b q : Bool) :
    form (atom P) (atom (next q)) (matrix (test b)) =
      2 * (if q then (1:ℂ) else -1) * (if b then -1 else Complex.I) := by
  rw [form_pauli]
  simp only [changes,atom_real]
  have inj : Function.Injective (witness q) := by
    intro a c h
    exact (checks q a).2.2.symm.trans
      ((congrFun h (.inr 0)).trans (checks q c).2.2)
  have ok (a : Bool) : atom P (witness q a) = 1 ∧
      atom (next q) (changed (witness q a)) = 1 := by
    rw [atom_eq,if_pos (checks q a).1,atom_eq,if_pos (checks q a).2.1]
    exact ⟨rfl,rfl⟩
  rw [two_terms _ _ inj, (ok false).1,(ok false).2,(ok true).1,(ok true).2,
    witness_coeff,witness_coeff]
  · ring
  · intro x h
    rw [← enumerate] at h
    rw [atom_eq,atom_eq]
    by_cases t : accepts P x
    · simp [show ¬accepts (next q) (changed x) from fun f => h ⟨t,f⟩]
    simp [t]

assert_kernel_only enumerate
assert_kernel_only exclude
assert_kernel_only transition
end
end TetraStereo.Clar.Circle
