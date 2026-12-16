import TetraStereo.Combinatorics.UniversalMolFluxDepthCube

/-!
# Which fixed palettes can represent independent steps?

Every admissible placement of the subset sums produces a translated
copy of exactly the same finite set. At each corner the direction of
an edge is forced by its parallel copy at the origin. A translation
and an independent choice of the first corner exhaust the changes.
Thus even a larger fixed palette must contain a full translated cube.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth

variable {K : Type} [Fintype K] (d : K → ℝ)

private theorem square {a b c z u v : ℝ}
    (ac : c-a = u ∨ c-a = -u) (bz : z-b = u ∨ z-b = -u)
    (ab : b-a = v ∨ b-a = -v) (cz : z-c = v ∨ z-c = -v) (ne : b ≠ c) :
    z-b = c-a := by
  rcases ac with h|h <;> rcases bz with j|j <;> first
    | exact j.trans h.symm
    | rcases ab with k|k <;> rcases cz with l|l <;> first
      | linarith
      | exfalso; apply ne; linarith

section
variable [DecidableEq K] (g : Finset K → ℝ)

private def Edges : Prop := ∀ (t : Finset K) (k : K), k ∉ t →
    g (insert k t) - g t = d k ∨ g (insert k t) - g t = -d k

omit [Fintype K] in
private theorem parallel (h : Edges d g) (inj : Function.Injective g)
    (t : Finset K) (k : K) (fresh : k ∉ t) :
    g (insert k t) - g t = g {k} - g ∅ := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih =>
    have ne : k ≠ j := by intro eq; exact fresh (eq ▸ Finset.mem_insert_self _ _)
    have missing : k ∉ t := fun m => fresh (Finset.mem_insert_of_mem m)
    have distinct : g (insert j t) ≠ g (insert k t) := by
      intro e
      have m : k ∈ insert j t := inj e ▸ Finset.mem_insert_self _ _
      exact fresh m
    have step := h (insert k t) j (by simp [Ne.symm ne,hj])
    rw [Finset.insert_comm j k] at step
    exact (square (h t k missing) (h (insert j t) k fresh) (h t j hj) step distinct).trans
      (ih missing)

private def toggle (a t : Finset K) :=
  Finset.univ.filter fun k => ¬ (k ∈ a ↔ k ∈ t)

private theorem translate (h : Edges d g) (inj : Function.Injective g) :
    ∃ b : ℝ, ∀ t : Finset K, ∃ u, g u = b + ∑ k ∈ t, d k := by
  let a := Finset.univ.filter fun k => g {k} - g ∅ = -d k
  refine ⟨g a,fun t => ⟨toggle a t,?_⟩⟩
  induction t using Finset.induction_on with
  | empty =>
    have eq : toggle a ∅ = a := by ext; simp [toggle]
    simp [eq]
  | @insert k t fresh ih =>
    rw [Finset.sum_insert fresh,add_comm (d k),← add_assoc,← ih]
    by_cases bit : k ∈ a
    · have neg : g {k} - g ∅ = -d k := (Finset.mem_filter.mp bit).2
      have ins : toggle a t = insert k (toggle a (insert k t)) := by
        ext i
        by_cases eq : i = k <;> simp [toggle,eq,bit,fresh]
      have eq := parallel d g h inj (toggle a (insert k t)) k (by simp [toggle,bit])
      rw [← ins,neg] at eq
      linarith
    have pos : g {k} - g ∅ = d k := by
      have z := h ∅ k (by simp)
      simp at z
      exact z.resolve_right fun e => bit (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)
    have ins : toggle a (insert k t) = insert k (toggle a t) := by
      ext i
      by_cases eq : i = k <;> simp [toggle,eq,bit,fresh]
    have eq := parallel d g h inj (toggle a t) k (by simp [toggle,bit,fresh])
    rw [← ins,pos] at eq
    linarith
end

theorem cube_image_translate (h : LinearIndependent ℤ d)
    {f : ℝ → ℝ} (hf : Keeps d (cube d) f) :
    ∃ b : ℝ, (cube d).image f = (cube d).image (b + ·) := by
  classical
  let g : Finset K → ℝ := fun t => f (∑ i ∈ t, d i)
  have steps : Edges d g := by
    intro t k fresh
    have add : ∑ j ∈ insert k t, d j = (∑ j ∈ t, d j) + d k := by
      rw [Finset.sum_insert fresh,add_comm]
    simp only [g,add]
    exact hf _ k (mem_cube d t) (add ▸ mem_cube d (insert k t))
  obtain ⟨b,hb⟩ := translate d g steps (cube_injective d h hf)
  refine ⟨b,Eq.symm (Finset.eq_of_subset_of_card_le ?_ ?_)⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨u,hu⟩ := hb t
    exact Finset.mem_image.mpr ⟨_,mem_cube d u,hu⟩
  have inject : Function.Injective (b + ·) := fun _ _ e => add_left_cancel e
  rw [Finset.card_image_of_injective _ inject,cube_image_card d h hf,cube_card d h]

theorem palette_iff_translate (h : LinearIndependent ℤ d) (P : Finset ℝ) :
    Palette d P ↔ ∃ b : ℝ, (cube d).image (b + ·) ⊆ P := by
  constructor
  · intro p
    obtain ⟨f,hf,inside⟩ := p (cube d)
    obtain ⟨b,eq⟩ := cube_image_translate d h hf
    exact ⟨b,eq ▸ Finset.image_subset_iff.mpr inside⟩
  rintro ⟨b,sub⟩ S
  refine ⟨fun x => b + foldDepth d x,fun x k _ _ => ?_,fun x _ => ?_⟩
  · simpa using foldDepth_step d h x k
  exact sub (Finset.mem_image.mpr ⟨_,foldDepth_mem d x,rfl⟩)

theorem optimal_palette_iff (h : LinearIndependent ℤ d) (P : Finset ℝ) :
    Palette d P ∧ P.card = 2 ^ Fintype.card K ↔
    ∃ b : ℝ, P = (cube d).image (b + ·) := by
  rw [palette_iff_translate d h]
  constructor
  · rintro ⟨⟨b,sub⟩,card⟩
    have inject : Function.Injective (b + ·) := fun _ _ e => add_left_cancel e
    exact ⟨b,Eq.symm (Finset.eq_of_subset_of_card_le sub (by
      rw [Finset.card_image_of_injective _ inject,cube_card d h,card]))⟩
  rintro ⟨b,rfl⟩
  have inject : Function.Injective (b + ·) := fun _ _ e => add_left_cancel e
  exact ⟨⟨b,Finset.Subset.refl _⟩,by rw [Finset.card_image_of_injective _ inject,cube_card d h]⟩

assert_kernel_only cube_image_translate
assert_kernel_only palette_iff_translate
assert_kernel_only optimal_palette_iff

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth
