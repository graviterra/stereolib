import TetraStereo.Combinatorics.UniversalMolClarSixFrameBoxed

/-! # Normalizing a largest minor bounds every coefficient by one
-/
namespace TetraStereo.Clar.Six.Frame
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial Bethe
variable {P Q : ℂ[X]} {S : Finset ℂ} {m i j : ℕ}

theorem Free.pivot (h : Free P Q) (p : P.natDegree ≤ m) (q : Q.natDegree ≤ m) :
    ∃ i j : Fin (m+1), minor P Q i j ≠ 0 ∧
      ∀ k ≤ m, ∀ l ≤ m, ‖minor P Q k l‖ ≤ ‖minor P Q i j‖ := by
  let f (u : Fin (m+1) × Fin (m+1)) := ‖minor P Q u.1 u.2‖
  obtain ⟨⟨i,j⟩,_,v⟩ := exists_max_image univ f univ_nonempty
  have e (k) (a : k ≤ m) (l) (b : l ≤ m) : ‖minor P Q k l‖ ≤ ‖minor P Q i j‖ :=
    v (⟨k,Nat.lt_succ_of_le a⟩,⟨l,Nat.lt_succ_of_le b⟩) (mem_univ _)
  obtain ⟨k,l,t⟩ := h
  obtain ⟨a,b⟩ := index_bound p q t
  exact ⟨i,j,norm_pos_iff.mp ((norm_pos_iff.mpr t).trans_le (e k a l b)),e⟩

theorem adjusted_bound (u : minor P Q i j ≠ 0)
    (v : ∀ k ≤ m, ∀ l ≤ m, ‖minor P Q k l‖ ≤ ‖minor P Q i j‖)
    (w : j ≤ m) (k) (b : k ≤ m) :
    ‖(adjust P Q (minor P Q i j)⁻¹ j).coeff k‖ ≤ 1 := by
  rw [adjust_coeff,norm_mul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr u),mul_one]
  exact v k b j w

theorem boxed (h : Free P Q) (p : P.natDegree ≤ m) (q : Q.natDegree ≤ m)
    (r : Reflect P) (t : Reflect Q) (s : Silent P Q S) :
    ∃ u v : Boxed m, Silent (body u) (body v) S ∧
      ∃ i j : Fin (m+1), Pins (body u) (body v) i j := by
  obtain ⟨i,j,e,b⟩ := h.pivot p q
  have g (k l : ℕ) : minor Q P k l = minor P Q l k := by simp [minor,mul_comm]
  have a : conj (minor P Q i j)⁻¹ = (minor P Q i j)⁻¹ := by
    rw [map_inv₀,reflected_minor r t]
  obtain ⟨u,x⟩ := represent (adjust_degree p q) (reflected_adjust r t a)
    (adjusted_bound e b (Nat.le_of_lt_succ j.isLt))
  have d : minor Q P j i ≠ 0 := by rw [g]; exact e
  have l (k) (w : k ≤ m) (l) (y : l ≤ m) : ‖minor Q P k l‖ ≤ ‖minor Q P j i‖ := by
    rw [g,g]
    exact b _ y _ w
  have o := adjusted_bound d l (Nat.le_of_lt_succ i.isLt)
  rw [g] at o
  obtain ⟨v,y⟩ := represent (adjust_degree q p) (reflected_adjust t r a) o
  exact ⟨u,v,by rw [x,y];exact adjust_silent s _ _ _,i,j,by rw [x,y];exact adjust_pins e⟩

assert_kernel_only boxed
end
end TetraStereo.Clar.Six.Frame
