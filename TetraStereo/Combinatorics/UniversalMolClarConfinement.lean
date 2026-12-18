import TetraStereo.Combinatorics.UniversalMolClarAxes

/-! # One common axis confines a competing total singlet

The computational distribution of a cover state fixes the competitor's
support, even if its only initial restriction is simultaneous-rotation
invariance of each pure component. The statement holds for mixtures.
-/
namespace TetraStereo.Clar.Quantum
open Finset Inertia Letter
open scoped Classical ComplexConjugate
noncomputable section

variable {J D U : Type*} [Fintype J] [DecidableEq J] [Fintype D] [DecidableEq D]
  [DecidableEq U] {r s : ℕ}

omit [Fintype J] in
theorem common_pair (j : J) (i k : U) (a : Letter) : Common a (atWord j (both i k a)) := by
  intro p q
  by_cases e : p = j
  · simp only [atWord,e,if_true,both]
    split <;> simp
  · simp [atWord,e]

theorem AxisData.mass {A : Ens (Lab J D) r} {B : Ens (Lab J D) s}
    (h : AxisData A B) : read A eye = read B eye := by
  simpa only [zero_measure,tensor_eye] using h one (fun _ => fun _ => one)
    (fun _ => fun _ => one) (fun _ _ => .inl rfl) (fun _ _ => .inl rfl)

theorem AxisData.tail {A : Ens (Lab J D) r} {B : Ens (Lab J D) s}
    (h : AxisData A B) : TailAgree A B := by
  intro j O ho
  rcases ho with rfl|⟨i,k,ne,rfl⟩
  · rw [insert_eye,tensor_eye,h.mass]
  have same (a : Letter) : read A (tensor eye (insertAt j (matrix (both i k a)))) =
      read B (tensor eye (insertAt j (matrix (both i k a)))) := by
    have e := h a (fun _ => fun _ => one) _ (fun _ _ => .inl rfl) (common_pair j i k a)
    rwa [zero_measure,measured_at] at e
  rw [swap_pauli ne,insert_scale,tensor_scale]
  simp only [insert_add,insert_eye,tensor_add,tensor_eye,read,pair_scaled,pair_add]
  unfold read at same
  have mass := h.mass
  unfold read at mass
  rw [same,same,same,mass]

theorem AxisData.core {A : Ens (Blocks J Ring.Site) r} {B : Ens (Blocks J Ring.Site) s}
    (h : AxisData (attach D A) (attach D B)) : LocalAgree A B := by
  have mass := h.mass
  rw [mass_attach,mass_attach] at mass
  intro j O ho
  rcases ho with rfl|⟨i,k,ne,rfl⟩
  · rw [insert_eye,mass]
  have same (a : Letter) : read A (insertAt j (matrix (both i k a))) =
      read B (insertAt j (matrix (both i k a))) := by
    have e := h a _ (fun _ => fun _ => one) (common_pair j i k a) (fun _ _ => .inl rfl)
    rwa [zero_measure,measured_at,read_core,read_core] at e
  rw [swap_pauli ne,insert_scale]
  simp only [insert_add,insert_eye,read,pair_scaled,pair_add]
  unfold read at same mass
  rw [same,same,same,mass]

theorem confine {X : Ens (Spin J) r} {B : Ens (Lab J D) s}
    (hb : Singlet B) (h : SameZ (prepare D X) B) : ∃ Y, B = prepare D Y := by
  have axes := all_axes (singlet X) hb h
  obtain ⟨C,rfl⟩ := force_tail axes.tail
  obtain ⟨Y,rfl⟩ := capture Ring.ortho Ring.witness X axes.core
  exact ⟨Y,rfl⟩

theorem confine_real {x : Spin J → ℂ} {B : Ens (Lab J D) s} (hx : RealVec x)
    (hb : Singlet B) (h : SameZ (prepare D (vector x)) B) :
    gram (prepare D (vector x)) = gram B := by
  obtain ⟨Y,rfl⟩ := confine hb h
  exact (prepare_inj ..).mpr (same_real_unique hx h)

theorem confine_pure {v : Spin J → ℂ} {B : Ens (Lab J D) 1} :
    (Singlet B ∧ SameZ (prepare D (vector v)) B) ↔
    ∃ w : Spin J → ℂ, B = prepare D (vector w) ∧ Same (chart v) (chart w) := by
  constructor
  · rintro ⟨hb,h⟩
    obtain ⟨Y,rfl⟩ := confine hb h
    have e : Y = vector (Quantum.ket Y 0) := by funext x j;fin_cases j;rfl
    exact ⟨_,congrArg (prepare D) e,same_chart_iff.mp (e ▸ h)⟩
  · rintro ⟨w,rfl,h⟩
    exact ⟨singlet _,same_chart_iff.mpr h⟩

assert_kernel_only confine
assert_kernel_only confine_real
assert_kernel_only confine_pure
end
end TetraStereo.Clar.Quantum
