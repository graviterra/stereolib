import TetraStereo.Combinatorics.UniversalMolClarSixSelectMenuStiefel

/-! # Lower bounds for every fixed list, allowing free real-product data
-/
namespace TetraStereo.Clar.Six.Menu
open Finset Quantum Inertia
open scoped Classical ComplexConjugate
noncomputable section

open Matching Support
variable {I S T : Type*} [Fintype I] [DecidableEq I] [Fintype S] [Fintype T]
  {E : I → I → Prop} {p q : ℕ}

theorem fixed_list (c : Chart E) (A : S → Bits I → ℂ) (L : T → Reading (Bits I))
    (a : p+1 ≤ Fintype.card (Drawing E)) (b : q+1 ≤ Fintype.card (Drawing E))
    (r : (((p+q).choose p : ℕ) : ZMod 2) ≠ 0)
    (h : Fintype.card S + Fintype.card T <
      p + q + toll (Fintype.card (Drawing E)) p (Fintype.card S)) :
    ∃ f g : Bits I → ℂ, Drawn E (vector f) ∧ Drawn E (vector g) ∧
      Rivals f g ∧ SameZ (vector f) (vector g) ∧ Six.Products (vector f) (vector g) ∧
      (∀ j, score (A j) f = score (A j) g) ∧
      (∀ j, L j (gram (vector f)) = L j (gram (vector g))) := by
  obtain ⟨x,y,z,d,e⟩ := combined (embed_inj c) A L a b r h
  exact ⟨_,_,wave_drawn x y,by rw [←map_neg]; exact wave_drawn x (-y),z,z.corner,z.products,d,e⟩

theorem mixed_lower (c : Chart E) {A : S → Bits I → ℂ} {L : T → Reading (Bits I)}
    (a : p+1 ≤ Fintype.card (Drawing E)) (b : q+1 ≤ Fintype.card (Drawing E))
    (r : (((p+q).choose p : ℕ) : ZMod 2) ≠ 0)
    (h : separates E (Sum.elim (fun i => readout (A i)) L)) :
    p + q + toll (Fintype.card (Drawing E)) p (Fintype.card S) ≤
      Fintype.card S + Fintype.card T := by
  by_contra! m
  obtain ⟨f,g,u,v,d,e,t,o,y⟩ := fixed_list c A L a b r m
  apply d.different (h f g u v d.left d.right e t ?_)
  rintro (i|i)
  · simp only [Sum.elim_inl,readout_score,o]
  exact y i

theorem linear_lower (c : Chart E) {L : T → Reading (Bits I)}
    (a : p+1 ≤ Fintype.card (Drawing E)) (b : q+1 ≤ Fintype.card (Drawing E))
    (r : (((p+q).choose p : ℕ) : ZMod 2) ≠ 0)
    (h : separates E L) : p + q ≤ Fintype.card T := by
  by_contra! n
  obtain ⟨f,g,d,e,z,t,k,_,o⟩ := fixed_list c (fun _ : Empty => 0) L a b r
    (by simpa [toll] using n)
  exact z.different (h f g d e z.left z.right t k o)

theorem rank_lower (c : Chart E) {A : T → Bits I → ℂ}
    (a : p+1 ≤ Fintype.card (Drawing E)) (b : q+1 ≤ Fintype.card (Drawing E))
    (r : (((p+q).choose p : ℕ) : ZMod 2) ≠ 0)
    (m : (Fintype.card (Drawing E)-(p+1))/2 ≤ p + q)
    (h : separates E (fun i => readout (A i))) :
    p + q + (Fintype.card (Drawing E)-(p+1))/2 ≤ Fintype.card T := by
  have l := linear_lower c a b r h
  by_contra! n
  obtain ⟨f,g,d,e,z,t,k,o,_⟩ := fixed_list c A (fun _ : Empty => 0) a b r
    (by simpa [toll,min_eq_right (m.trans l)] using n)
  exact z.different (h f g d e z.left z.right t k fun j => by
    rw [readout_score,readout_score,o])

assert_kernel_only fixed_list
assert_kernel_only mixed_lower
assert_kernel_only linear_lower
assert_kernel_only rank_lower
end
end TetraStereo.Clar.Six.Menu
