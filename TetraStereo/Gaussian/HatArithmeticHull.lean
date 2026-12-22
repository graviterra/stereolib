import TetraStereo.Gaussian.HatArithmeticVectors

/-!
# Graviterra — what the full arithmetic scalar action reconstructs

Among arithmetic predicates, invariance under every endomorphism over
the common center is exactly definition by simultaneous homogeneous
scalar equations. No ranks on the endomorphisms are assumed. The domain
is the original arithmetic function space.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Vectors

open Filter Function Set Extension

variable {S : System} [Module ℚ (Space S)] {N : ℕ → ℕ}
  (d : Dyadic S N) (hn : Tendsto N (along S) atTop)

def promote (T : Module.End ℚ (Space S)) (hT : EndPreserves (table S) T) :
    letI := action S
    Module.End (Center S) (Space S) := by
  letI := action S
  exact { T.toAddMonoidHom with
    map_smul' := fun a x => LinearMap.congr_fun ((core_mem.mp a.property).1 T hT) x }

include d hn in
theorem reconstruction {I : Type} [Fintype I] {P : Set (I → Space S)} (hp : Named P) :
    letI := action S
    Extension.Invariant (Center S) P ↔ P = Extension.Hull (Center S) P := by
  letI := action S
  obtain ⟨P,rfl⟩ := hp
  obtain ⟨x,hx,hg⟩ := generated P
  have ht : Tests (Center S) (Space S) := tests d hn
  apply ht.fixed (hat P) x hx
  intro y hy
  obtain ⟨T,hT,rfl⟩ := (support_orbit x y).mp (hg _ (support_mem x) hy)
  intro a ha
  change row (promote T hT ∘ x) a = 0
  rw [row_comp,ha,map_zero]

def LinearInvariant (P : Set (Space S)) : Prop :=
  letI := action S
  ∀ T : Module.End (Center S) (Space S), ∀ x ∈ P, T x ∈ P

include d hn in
theorem unary_hull {P : Set (Space S)} (hp : Hat.Single P) (h : LinearInvariant P)
    {y : Space S} (hy : ∀ a : Center S, (∀ x ∈ P, a.val x = 0) → a.val y = 0) :
    y ∈ P := by
  letI := action S
  obtain ⟨L,rfl⟩ := hp
  have hi : Extension.Invariant (Center S) (hat L) := by
    intro T x hx
    have hem : (fun _ : Unit => x ()) = x := by funext i; cases i; rfl
    have ht : x () ∈ un L := by
      change (fun _ : Unit => x ()) ∈ hat L
      rwa [hem]
    have h' : (fun _ : Unit => T (x ())) ∈ hat L := h T _ ht
    change T ∘ x ∈ hat L
    rw [← hem]
    exact h'
  have he := (reconstruction d hn (show Named (hat L) from ⟨L,rfl⟩)).mp hi
  change (fun _ : Unit => y) ∈ hat L
  apply he.symm.subset
  intro a ha
  have hm (x) (hx : x ∈ un L) : (a ()).val x = 0 := by
    change a () • x = 0
    simpa [row] using ha (fun _ : Unit => x) hx
  have hm' : a () • y = 0 := hy (a ()) hm
  simpa [row] using hm'

theorem kernel_invariant (a : Center S) :
    LinearInvariant {x | a.val x = 0} := by
  letI := action S
  intro T x hx
  change a • x = 0 at hx
  change a • T x = 0
  rw [← map_smul,hx,map_zero]

#print axioms promote
#print axioms reconstruction
#print axioms unary_hull
#print axioms kernel_invariant

end Graviterra.Hat.Arithmetic.Vectors
