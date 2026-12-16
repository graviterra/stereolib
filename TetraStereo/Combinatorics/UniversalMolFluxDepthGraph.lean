import TetraStereo.Combinatorics.UniversalMolFluxDepthLaw

/-!
# From sets of heights to arbitrary graphs of prescribed jumps

Use an arbitrary relation B for the observed pairs. Its orientation
only lists constraints. The degree counts neighbors in either
direction. A horizontal edge, when allowed, has zero depth jump,
which is consistent with positive spatial length.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth


variable {K I : Type} {d : K → ℝ}

def Cap (B : I → I → Prop) (degree : ℕ) : Prop :=
  ∀ i, ∃ s : Finset I, s.card ≤ degree ∧ ∀ j, B i j ∨ B j i → j ∈ s

def Admits (d : K → ℝ) (flat : Bool) (x y : ℝ) : Prop :=
  (flat = true ∧ y = x) ∨ ∃ k, y = x + d k ∨ x = y + d k

def Legal (d : K → ℝ) (flat : Bool) (B : I → I → Prop) (x : I → ℝ) : Prop :=
  ∀ i j, B i j → Admits d flat (x i) (x j)

def Copies (B : I → I → Prop) (x y : I → ℝ) : Prop :=
  ∀ i j, B i j → (y j - y i)^2 = (x j - x i)^2

def GraphBound (d : K → ℝ) (flat : Bool) (degree n : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] (B : I → I → Prop) (x : I → ℝ),
    Cap B degree → Legal d flat B x →
      ∃ y, Copies B x y ∧ (Finset.univ.image y).card ≤ n

theorem Keeps.copy {S : Finset ℝ} {f : ℝ → ℝ} (h : Keeps d S f)
    {flat : Bool} {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) (a : Admits d flat x y) :
    (f y - f x)^2 = (y - x)^2 := by
  rcases a with ⟨_,rfl⟩|⟨k,rfl|rfl⟩
  · simp
  · rcases h x k hx hy with e|e <;> simp [e]
  rw [← neg_sub (f (y + d k)) (f y),← neg_sub (y + d k) y,neg_sq,neg_sq]
  rcases h y k hy hx with e|e <;> simp [e]

theorem BoundedLevels.graph {n : ℕ} (h : BoundedLevels d n) (flat : Bool) (degree : ℕ) :
    GraphBound d flat degree n := by
  intro J _ B x _ ok
  obtain ⟨f,hf,b⟩ := h (Finset.univ.image x)
  have mem (i : J) : x i ∈ Finset.univ.image x := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  refine ⟨f ∘ x,fun i j edge => hf.copy (mem i) (mem j) (ok i j edge),?_⟩
  rwa [Finset.image_image] at b

assert_kernel_only Keeps.copy
assert_kernel_only BoundedLevels.graph
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth

