import TetraStereo.Combinatorics.UniversalMolClarTorusSections

/-! # Exact reconstruction in the product code

Choose one nonvanishing outcome for each local basis vector. Products
of these outcomes isolate the global coordinates. A function whose
sections belong to the local code is determined by its values there.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
variable {h : ℕ} {f g : State h → ℂ}

theorem local_point (u : Bool) : ∃ x, localKet u x ≠ 0 := by
  by_contra! a
  have n := local_norm u
  simp [a] at n

def pin (u : Bool) := (local_point u).choose
theorem pin_ne (u : Bool) : localKet u (pin u) ≠ 0 := (local_point u).choose_spec
theorem pin_off {u v : Bool} (e : u ≠ v) : localKet u (pin v) = 0 :=
  (mul_eq_zero.mp (local_disjoint e (pin v))).resolve_right (pin_ne v)

theorem local_ext {p q : PatchVector} (a : LocalCode p) (b : LocalCode q)
    (t : ∀ u, p (pin u) = q (pin u)) : p = q := by
  obtain ⟨r,s,j⟩ := a
  obtain ⟨w,v,k⟩ := b
  have z₀ := t false
  have z₁ := t true
  rw [j,k,pin_off (show true ≠ false by decide),mul_zero,mul_zero,add_zero,add_zero] at z₀
  rw [j,k,pin_off (show false ≠ true by decide),mul_zero,mul_zero,zero_add,zero_add] at z₁
  have e := mul_right_cancel₀ (pin_ne false) z₀
  have m := mul_right_cancel₀ (pin_ne true) z₁
  exact funext fun x => by rw [j,k,e,m]

def corner (s : Label h) : State h := (separateBlocks h).symm (pin ∘ s)

@[simp] theorem slice_corner (s : Label h) : slice (corner s) = pin ∘ s :=
  (separateBlocks h).apply_symm_apply _

theorem corner_ne (s : Label h) : code s (corner s) ≠ 0 := by
  rw [code,slice_corner]
  exact prod_ne_zero_iff.mpr fun j _ => pin_ne (s j)

theorem corner_off {s t : Label h} (n : t ≠ s) : code t (corner s) = 0 :=
  (mul_eq_zero.mp (code_disjoint n (corner s))).resolve_right (corner_ne s)

theorem extend_corners (a : Sections f) (b : Sections g)
    (z : ∀ s, f (corner s) = g (corner s)) (S : Finset (Fin h))
    (x : State h) (s : Label h) (t : ∀ j ∉ S, slice x j = pin (s j)) : f x = g x := by
  induction S using Finset.induction_on generalizing x s with
  | empty =>
    have e : x = corner s := by
      apply (separateBlocks h).injective
      change slice x = slice (corner s)
      rw [slice_corner]
      exact funext fun j => t j (notMem_empty _)
    rw [e,z]
  | @insert j S _ ih =>
    have k : ∀ u, f (splice x j (pin u)) = g (splice x j (pin u)) := by
      intro u
      apply ih _ (Function.update s j u)
      intro i m
      by_cases n : i = j
      · subst i
        rw [slice_here,Function.update_self]
      rw [slice_there _ n,Function.update_of_ne n,t i (by simp [m,n])]
    have e := congrFun (local_ext (a x j) (b x j) k) (slice x j)
    simpa only [splice_same] using e

theorem sections_ext (a : Sections f) (b : Sections g)
    (z : ∀ s, f (corner s) = g (corner s)) : f = g :=
  funext fun x => extend_corners a b z univ x (fun _ => false)
    (fun _ n => (n (mem_univ _)).elim)

def superpose (c : Label h → ℂ) : State h → ℂ := ∑ s, c s • code s

theorem superpose_apply (c : Label h → ℂ) (x : State h) :
    superpose c x = ∑ s, c s * code s x := by simp [superpose,sum_apply]

theorem superpose_inside (c : Label h → ℂ) :
    superpose c ∈ Support.span (Support.graph (inside h)) univ :=
  Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (code_inside s)

theorem superpose_mem (c : Label h → ℂ) :
    superpose c ∈ Support.span (Support.graph (edge h)) univ :=
  Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (code_mem s)

theorem superpose_support (c : Label h → ℂ) : OnCode (superpose c) := by
  intro x n
  by_contra! z
  exact n (by simp [superpose_apply,z])

theorem superpose_at (c : Label h → ℂ) {s : Label h} {x : State h}
    (n : code s x ≠ 0) : superpose c x = c s * code s x := by
  rw [superpose_apply,sum_eq_single_of_mem s (mem_univ _)]
  intro t _ e
  rw [(mul_eq_zero.mp (code_disjoint e x)).resolve_right n,mul_zero]

theorem superpose_injective : Function.Injective (superpose (h := h)) := by
  intro c d e
  funext s
  have k := congrFun e (corner s)
  rw [superpose_at c (corner_ne s),superpose_at d (corner_ne s)] at k
  exact mul_right_cancel₀ (corner_ne s) k

def extract (f : State h → ℂ) (s : Label h) := f (corner s) / code s (corner s)

@[simp] theorem extract_superpose (c : Label h → ℂ) : extract (superpose c) = c :=
  funext fun s => by rw [extract,superpose_at c (corner_ne s),mul_div_cancel_right₀ _ (corner_ne s)]

theorem reconstruct (a : Sections f) : superpose (extract f) = f := by
  refine sections_ext (sections (superpose_inside _) (superpose_support _)) a fun s => ?_
  rw [superpose_at _ (corner_ne s),extract,div_mul_cancel₀ _ (corner_ne s)]

theorem expand (m : f ∈ Support.span (Support.graph (inside h)) univ) (s : OnCode f) :
    ∃! c, superpose c = f :=
  ⟨extract f,reconstruct (sections m s),fun _ e => superpose_injective
    (e.trans (reconstruct (sections m s)).symm)⟩

assert_kernel_only sections_ext
assert_kernel_only superpose_mem
assert_kernel_only superpose_injective
assert_kernel_only reconstruct
assert_kernel_only expand
end
end TetraStereo.Clar.Torus
