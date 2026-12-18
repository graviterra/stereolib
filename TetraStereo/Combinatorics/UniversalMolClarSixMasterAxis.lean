import TetraStereo.Combinatorics.UniversalMolClarSixMasterReflection

/-! # Folding with ordinary or tangent anchors
-/
namespace TetraStereo.Clar.Six.Master
open Finset Curve Frame Eight
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial Bethe
variable {D T : Finset ℂ} {P Q : ℂ[X]} {n r : ℕ}

structure Line (D : Finset ℂ) : Prop where
  above : Above D
  neg : ∀ z ∈ D, conj z = -z

theorem Line.negative (l : Line D) (h : Silent P Q D) :
    ∀ x ∈ doubled D, (skew P Q).eval x = 0 := by
  have g (x : ℂ) (u : x ∈ D) : secant P Q x (-x) = 0 := by
    rw [←l.neg x u]
    exact h _ u
  intro z u
  rw [skew,evaluate]
  rcases mem_union.mp u with k|k
  · exact g z k
  obtain ⟨w,i,rfl⟩ := mem_image.mp k
  rw [l.neg _ i,neg_neg]
  have v := g w i
  rw [secant] at v ⊢
  linear_combination -v

theorem folded_out (a : Above T) (f : Flexible r T) (e : n ≤ 2*r+1)
    (p : P.natDegree ≤ n) (q : Q.natDegree ≤ n) (t : Reflect P) (u : Reflect Q)
    (g : Free P Q) (h : Silent P Q (D ∪ T.image root)) (z : skew P Q = 0) : False := by
  have x : Resonant P Q := sub_eq_zero.mp z
  obtain ⟨H,A,B,d,i,j⟩ := real_descent g x t u p q
  obtain ⟨V,w,v,s⟩ := d.survive a (again x fun _ o => h _ (mem_union_right _ o))
  have c := d.first
  have b := d.second
  exact f (max A.natDegree B.natDegree) V w (by omega)
    A B (le_max_left _ _) (le_max_right _ _) i j d.free s

theorem Line.section (l : Line D) (d : n ≤ D.card) (a : Above T)
    (f : Flexible r T) (e : n ≤ 2*r+1) : RealSection n (D ∪ T.image root) := by
  intro P Q p q t u g h
  refine folded_out a f e p q t u g h ?_
  exact kill l.above (skew_degree p q) (simple_zero _ _) (by omega)
    (l.negative fun _ o => h _ (mem_union_left _ o))

theorem Line.pencil (l : Line D) (d : n ≤ D.card+1) (a : Above T)
    (f : Flexible r T) (e : n ≤ 2*r+1) : Pencil n (D ∪ T.image root) := by
  intro P Q p q t u g w h
  refine folded_out a f e p q t u g h ?_
  exact kill l.above (skew_degree p q) (triple_zero w) (by omega)
    (l.negative fun _ o => h _ (mem_union_left _ o))

assert_kernel_only Line.section
assert_kernel_only Line.pencil
end
end TetraStereo.Clar.Six.Master
