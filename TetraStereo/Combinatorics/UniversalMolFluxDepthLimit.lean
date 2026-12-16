import TetraStereo.Combinatorics.UniversalMolFluxDepthOdd
import TetraStereo.Combinatorics.UniversalMolFluxDepthPump

/-!
# No uniform bound even with a different set of levels per instance

One positive spacing t in the input works for every requested size.
A finite pattern forces its first m+1 multiples to go to a nonconstant
arithmetic progression.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth

variable {K : Type} {d : K → ℝ} {k : K}

def Ruler (d : K → ℝ) (t : ℝ) (m : ℕ) (S : Finset ℝ) : Prop :=
  (∀ i : ℕ, i ≤ m → (i : ℝ) * t ∈ S) ∧
  ∀ f, Keeps d S f → f t - f 0 ≠ 0 ∧
    ∀ i : ℕ, i ≤ m → f ((i : ℝ) * t) = f 0 + i * (f t - f 0)

theorem rulers [Fintype K] (pos : ∀ i, 0 < d i) (inj : Function.Injective d)
    (dep : ¬LinearIndependent ℤ d) :
    ∃ t : ℝ, 0 < t ∧ ∀ m : ℕ, ∃ S : Finset ℝ, Ruler d t m S := by
  obtain ⟨j,n,odd,p⟩ := odd_period pos inj dep
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => odd ⟨0,by omega⟩
  refine ⟨(n : ℝ) * d j,mul_pos (by exact_mod_cast hn) (pos j),fun m => ?_⟩
  obtain ⟨S,h⟩ := (run_ne (pos j) odd).both (progression p m)
  refine ⟨S ∪ (Finset.range (m+1)).image (fun i : ℕ => (i : ℝ) * ((n : ℝ) * d j)),
    fun i hi => Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi),rfl⟩),
    fun f hf => h f (hf.mono d Finset.subset_union_left)⟩

theorem Ruler.lower {m : ℕ} {t : ℝ} {S : Finset ℝ} {f : ℝ → ℝ}
    (r : Ruler d t m S) (h : Keeps d S f) : m < (S.image f).card := by
  obtain ⟨nz,eq⟩ := r.2 f h
  let g : ℕ → ℝ := fun i => f 0 + i * (f t - f 0)
  have inj : Function.Injective g := by
    intro a b hab
    have e : (a : ℝ) = b := mul_right_cancel₀ nz (add_left_cancel hab)
    exact_mod_cast e
  have sub : (Finset.range (m+1)).image g ⊆ S.image f := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    have le := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact Finset.mem_image.mpr ⟨_,r.1 i le,eq i le⟩
  have bound := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj,Finset.card_range] at bound
  exact bound

theorem independent_of_bound [Fintype K] (pos : ∀ i, 0 < d i) (inj : Function.Injective d)
    {n : ℕ} (h : BoundedLevels d n) : LinearIndependent ℤ d := by
  by_contra dep
  obtain ⟨_,_,force⟩ := rulers pos inj dep
  obtain ⟨S,r⟩ := force n
  obtain ⟨_,hf,le⟩ := h S
  exact (r.lower hf).not_ge le

assert_kernel_only rulers
assert_kernel_only Ruler.lower
assert_kernel_only independent_of_bound
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth

