import TetraStereo.Combinatorics.UniversalMolClarCircuit
import TetraStereo.Combinatorics.UniversalMolClarStripeCollision
import TetraStereo.Combinatorics.UniversalMolClarAngles

/-! # What a single missing real pairing can hide -/
namespace TetraStereo.Clar.Matching
open Finset Columns MvPolynomial
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop}
  {a b : Coeff E} {d e : Double E}

def coupling (a : Coeff E) (d : Double E) :=
  ∑ x : Drawing E × Drawing E, if duo x.1 x.2 = d then a x.1 * conj (a x.2) else 0

def EqualZ (a b : Coeff E) := ∀ z, Complex.normSq (signal E a z) = Complex.normSq (signal E b z)
def EqualAll (a b : Coeff E) := normSq (wave a) = normSq (wave b)

theorem expand (a : Coeff E) : normSq (wave a) = Stripe.combination (coupling a) := by
  simp only [Stripe.combination,coupling,map_sum,Finset.sum_mul]
  rw [sum_comm]
  simp only [normSq,wave,map_sum,sum_mul,mul_sum,Fintype.sum_prod_type]
  conv_lhs => rw [sum_comm]
  apply sum_congr rfl
  intro P _
  apply sum_congr rfl
  intro Q _
  rw [sum_eq_single_of_mem (duo P Q) (mem_univ _),if_pos rfl,
      ←factor P.val Q.val (duo P Q) rfl,map_mul,bar_dimer,map_mul]
  · have bc : bar (C (a Q) : Poly (Sites I)) = C (conj (a Q)) := by simp [bar]
    rw [bc];ring
  intro d _ ne
  rw [if_neg (Ne.symm ne),map_zero,zero_mul]

theorem coupling_iff (c : Chart E) : EqualAll a b ↔ coupling a = coupling b := by
  rw [EqualAll,expand,expand]
  refine ⟨fun h => Stripe.extract c (fun _ => by rw [h]),?_⟩
  intro h;rw [h]

theorem atZ (a : Coeff E) (z : Bits I) :
    eval (pt z) (normSq (wave a)) = (Complex.normSq (signal E a z) : ℂ) := by
  rw [←wave_eval,normSq,map_mul,evalBar (realGrid (point_grid _)),
    Complex.normSq_eq_conj_mul_self,mul_comm]
  rfl

theorem EqualZ.relation (h : EqualZ a b) (z : Bits I) :
    ∑ d, (coupling a d - coupling b d) * entry d z = 0 := by
  have k : eval (pt z) (normSq (wave a)) = eval (pt z) (normSq (wave b)) := by
    rw [atZ,atZ,h]
  rw [expand,expand] at k
  simpa only [Stripe.combination,map_sum,map_mul,eval_C,corner,sub_mul,sum_sub_distrib,
    sub_eq_zero] using k

theorem EqualZ.lengths (c : Chart E) (h : EqualZ a b) (P : Drawing E) :
    Complex.normSq (a P) = Complex.normSq (b P) := by
  obtain ⟨z,u⟩ := isolate_value c P
  rw [←u a,←u b,h]

theorem EqualZ.same (loss : SingleLoss d e) (h : EqualZ a b) (k : Double E)
    (nd : k ≠ d) (ne : k ≠ e) : coupling a k = coupling b k :=
  sub_eq_zero.mp ((loss.only _ h.relation).1 k nd ne)

theorem EqualZ.split (loss : SingleLoss d e) (h : EqualZ a b) :
    coupling a d + coupling a e = coupling b d + coupling b e := by
  have r := (loss.only _ h.relation).2
  linear_combination r

theorem EqualZ.decode (c : Chart E) (loss : SingleLoss d e) (h : EqualZ a b) :
    EqualAll a b ↔ coupling a d = coupling b d := by
  rw [coupling_iff c]
  refine ⟨fun g => congrFun g _,fun hd => ?_⟩
  funext k
  by_cases nd : k = d
  · rwa [nd]
  by_cases ne : k = e
  · subst k; exact add_left_cancel (hd.symm ▸ h.split loss)
  exact h.same loss k nd ne

theorem EqualZ.flip (h : EqualZ a b) : EqualZ b a := fun z => (h z).symm
theorem EqualZ.link {t : Coeff E} (h : EqualZ a b) (g : EqualZ b t) : EqualZ a t :=
  fun z => (h z).trans (g z)

assert_kernel_only coupling_iff
assert_kernel_only EqualZ.decode
end
end TetraStereo.Clar.Matching
