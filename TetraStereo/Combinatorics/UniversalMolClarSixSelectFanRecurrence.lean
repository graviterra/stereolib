import TetraStereo.Combinatorics.UniversalMolClarSixSelectFanProduct

/-! # The Pascal recurrence for antipodal colorings
-/
namespace TetraStereo.Clar.Six.Fan
open Finset Parity
open scoped Classical
noncomputable section

variable {J K I : Type*} [Fintype I] {N n : ℕ}
  {c : Paint (J ⊕ K) I} {A : List J} {B : List K} {i : J} {j : K}

def mass (c : Paint (J ⊕ K) I) (N : ℕ) (A : List J) (B : List K) (n : ℕ) :=
  tensor (hemi N true A) (hemi N true B) (W c n)

@[simp] theorem mass_left (c : Paint (J ⊕ K) I) (N : ℕ) (B : List K) (n : ℕ) :
    mass c N [] B n = 0 := by simp [mass,hemi,tensor_zero_left]

@[simp] theorem mass_right (c : Paint (J ⊕ K) I) (N : ℕ) (A : List J) (n : ℕ) :
    mass c N A [] n = 0 := by simp [mass,hemi,tensor_zero_right]

@[simp] theorem start (c : Paint (J ⊕ K) I) (N : ℕ) (i : J) (j : K) :
    mass c N [i] [j] 0 = 1 := by rw [mass,tensor_apply,singleton,singleton]; rfl

variable [Fintype J] [Fintype K]

theorem Guard.recurrence (h : Guard c N) (m : 0 < N) (a : (i::A).Nodup) (b : (j::B).Nodup)
    (n : ℕ) :
    mass c N (i::A) (j::B) (n+1) = mass c N A (j::B) n + mass c N (i::A) B n := by
  obtain ⟨e,d⟩ := List.nodup_cons.mp a
  obtain ⟨f,t⟩ := List.nodup_cons.mp b
  rw [mass,step c n true,←boundary_apply,tensor_bd,equator N e,equator N f,
    shell_split N d,shell_split N t,tensor_add_left,tensor_add_right]
  simp only [AddMonoidHom.add_apply,h.exchange_left m d b,h.exchange_right m a t,
    ←map_add,cut_add,mass]

theorem Guard.zero (h : Guard c N) (m : 0 < N) (a : A.Nodup) (b : B.Nodup)
    (r : Fintype.card I ≤ n) :
    mass c N A B n = 0 := by
  rw [mass,tensor_apply]
  apply (hemi_outer m a true).toZero
  intro S p x
  apply (hemi_outer m b true).toZero
  intro T q y
  exact vanishes (h _ _ _ _ x y).1 r

assert_kernel_only Guard.recurrence
assert_kernel_only Guard.zero
end
end TetraStereo.Clar.Six.Fan
