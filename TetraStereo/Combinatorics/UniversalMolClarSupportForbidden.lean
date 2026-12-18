import TetraStereo.Combinatorics.UniversalMolClarSupportAttachment

/-! # Forbidden residual words force forbidden extensions

If both residual words are impossible on the same spectator assignment,
all three entries in the corresponding Hamming layer are forbidden.
This stronger statement is crucial for the stability constant.
-/
namespace TetraStereo.Clar.Support
open Finset Quantum
open scoped Classical ComplexConjugate
noncomputable section
variable {V : Type*} [DecidableEq V] {E : V → V → Prop} {S : Finset V}
  {i a b : V} {x : Spin V} {f : Spin V → ℂ} {p : V → V}

theorem Fits.outside (t : Fits S p x) (h : Covers E S p) (n : i ∉ S) :
    Fits S p (flipAt i x) := by
  intro j m
  rw [flip_away (show j ≠ i by rintro rfl;exact n m),
    flip_away (show p j ≠ i by rintro rfl;exact n (h j m).1)]
  exact t j m

theorem Admissible.outside (t : Admissible E S x) (n : i ∉ S) :
    Admissible E S (flipAt i x) := by
  obtain ⟨p,h,k⟩ := t
  exact ⟨p,h,k.outside h n⟩

theorem mark_outside (u : Uses S f) (n : i ∉ S) (x : Spin V) :
    mark E S f (flipAt i x) = mark E S f x := by
  have e : Admissible E S (flipAt i x) ↔ Admissible E S x :=
    ⟨fun q => by simpa using q.outside n,fun q => q.outside n⟩
  simp only [mark,e,u.away i n]

theorem erase_forced (hi : i ∈ S) (h : Covers E S p) (e : p i = a)
    {j : V} (n : j ∉ cut S i a) (t : Fits S p (flipAt j x)) :
    Admissible E (cut S i a) x := by
  have r := h.delete hi e
  have m : Fits (cut S i a) p (flipAt j x) :=
    fun y hy => t _ (mem_cut.mp hy).2.2
  exact ⟨p,r,by simpa using m.outside r n⟩

theorem only_arm (hi : i ∈ S) (k : ∀ j ∈ neighbours E S i, j = a)
    (z : Admissible E S (flipAt a x)) : Admissible E (cut S i a) x := by
  obtain ⟨p,h,t⟩ := z
  obtain ⟨m,l,_⟩ := h i hi
  exact erase_forced hi h (k _ (mem_neighbours.mpr ⟨m,l⟩)) (by simp [cut]) t

theorem either_arm (hi : i ∈ S) (k : ∀ j ∈ neighbours E S i, j = a ∨ j = b)
    (z : Admissible E S (flipAt i x)) :
    Admissible E (cut S i a) x ∨ Admissible E (cut S i b) x := by
  obtain ⟨p,h,t⟩ := z
  obtain ⟨m,l,_⟩ := h i hi
  rcases k _ (mem_neighbours.mpr ⟨m,l⟩) with v|v
  · exact Or.inl (erase_forced hi h v (by simp [cut]) t)
  · exact Or.inr (erase_forced hi h v (by simp [cut]) t)

theorem force_arm (hi : i ∈ S) (k : ∀ j ∈ neighbours E S i, j = a ∨ j = b)
    (d : i ≠ a) (r : a ≠ b) (u : x i = x b)
    (z : Admissible E S (flipAt a x)) : Admissible E (cut S i a) x := by
  obtain ⟨p,h,t⟩ := z
  obtain ⟨m,l,_⟩ := h i hi
  rcases k _ (mem_neighbours.mpr ⟨m,l⟩) with v|v
  · exact erase_forced hi h v (by simp [cut]) t
  · exact (t _ hi (by rw [v,flip_away d,flip_away r.symm,u])).elim

variable [Fintype V]

theorem loss_pair (d : i ≠ a) (u : Uses (cut S i a) f) :
    loss E (cut S i a) f = 2 * ∑ x ∈ shell {i,a}, mark E (cut S i a) f x :=
  residual_two d _ (mark_outside u (by simp [cut]))

theorem loss_branch (d : i ≠ a) (e : i ≠ b) (r : a ≠ b)
    (u : Uses (cut S i a) f) :
    loss E (cut S i a) f = 4 * ∑ x ∈ shell {i,a,b}, mark E (cut S i a) f x :=
  residual_three d e r _ (mark_outside u (by simp [cut])) (mark_outside u (by simp [cut]))

assert_kernel_only only_arm
assert_kernel_only either_arm
assert_kernel_only force_arm
assert_kernel_only loss_branch
end
end TetraStereo.Clar.Support
