import TetraStereo.Combinatorics.UniversalMolClarTorCostLaw

/-! # A four-spin Z budget recovers every local diagonal law

Smaller cylinder events are obtained by summing over the other
labels. All such tests here have zero off-axis charge.
-/
namespace TetraStereo.Clar.TorCost.Locality
open Finset Inertia Letter Quantum Torus
open scoped Classical ComplexConjugate
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {h i n m f : ℕ}

def cap (S : Finset V) (x : Spin V) : Spin V := fun a => if a ∈ S then x a else false

omit [Fintype V] in
theorem cap_eq (S : Finset V) (x y : Spin V) :
    cap S x = cap S y ↔ ∀ a ∈ S, x a = y a := by
  rw [funext_iff]
  exact forall_congr' fun k => by by_cases e : k ∈ S <;> simp [cap,e]

def mass (p : Law V) (S : Finset V) (x : Spin V) :=
  ∑ y, if cap S y = cap S x then p y else 0

theorem cap_mean (p : Law V) {S : Finset V} {G : Law V} (g : reads S G) :
    mean p G = ∑ x, if cap S x = x then mass p S x * G x else 0 := by
  simp only [mass,sum_mul,ite_sum_zero]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro y _
  have e : cap S (cap S y) = cap S y := (cap_eq S _ _).mpr fun j m => by simp [cap,m]
  have k : G (cap S y) = G y := g _ _ ((cap_eq S _ _).mp e)
  rw [sum_eq_single_of_mem (cap S y) (mem_univ _),if_pos e,if_pos e.symm,k]
  intro x _ n
  by_cases p : cap S x = x
  · rw [if_pos p,p,if_neg (Ne.symm n),zero_mul]
  · rw [if_neg p]

theorem cut_mass (A : Ens (Spin V) i) (S : Finset V) (x : Spin V) :
    read A (cut S x x) = (mass (law A) S x : ℂ) := by
  have eq (a b : Spin V) : keptLabels S x x a b ↔ cap S a = cap S x ∧ b = a := by
    rw [cap_eq]
    constructor
    · intro q
      refine ⟨fun j m => ?_,?_⟩
      · have t := q j
        rw [if_pos m] at t
        exact t.1
      funext j
      have t := q j
      split at t
      · exact t.2.trans t.1.symm
      · exact t.symm
    · rintro ⟨q,rfl⟩ j
      split
      next m => exact ⟨q j m,q j m⟩
      · rfl
  rw [← partial_read]
  simp only [partialTrace,eq,ite_and,mass,Complex.ofReal_sum]
  apply sum_congr rfl
  intro a _
  by_cases p : cap S a = cap S x
  · simp only [p,ite_true,sum_ite_eq',mem_univ,Support.row_mass,law]
  · simp [p]

theorem cut_span_z (S : Finset V) (x : Spin V) :
    Span (fun M => ∃ w, ZWord w ∧ support w ⊆ S ∧ M = matrix w) (cut S x x) := by
  let P := fun j M => ∃ a, (a = one ∨ a = Z) ∧ (j ∉ S → a = one) ∧ M = pauli a
  have p (j) : Span (P j) (if j ∈ S then single (x j) (x j) else eye) := by
    have u : Span (P j) eye := .atom ⟨one,Or.inl rfl,fun _ => rfl,pauli_one.symm⟩
    by_cases q : j ∈ S
    · have d : diagPart (single (x j) (x j)) = single (x j) (x j) := by
        funext a b
        cases a <;> cases b <;> cases x j <;> simp [diagPart,single]
      rw [if_pos q,← d]
      exact span_diag u (.atom ⟨Z,Or.inr rfl,fun n => (n q).elim,rfl⟩) _
    rw [if_neg q]
    exact u
  apply (tens_span _ (P := P) p).mono
  rintro _ ⟨M,m,rfl⟩
  unfold P at m
  choose w g using m
  exact ⟨w,fun j => (g j).1,fun j b => by_contra fun n => (mem_filter.mp b).2 ((g j).2.1 n),
    congrArg tens (funext fun j => (g j).2.2)⟩

theorem four_z {A : Ens (Torus.State h) i} {B : Ens (Torus.State h) n}
    {r : Bool} (l : 4 ≤ m) (d : Observes r m f A B) :
    TestsOn univ (law A) (law B) := by
  intro S _ k G g
  rw [cap_mean _ g,cap_mean _ g]
  apply sum_congr rfl
  intro x _
  have e : mass (law A) S x = mass (law B) S x := by
    apply Complex.ofReal_injective
    rw [← cut_mass,← cut_mass]
    apply Span.equal (cut_span_z S x)
    rintro _ ⟨w,p,u,rfl⟩
    apply d
    · intro _ j
      rcases p j with a|a <;> simp [a]
    · exact (card_le_card u).trans (k.trans l)
    · have z : other Z w = 0 := by
        apply card_eq_zero.mpr
        ext j
        rcases p j with a|a <;> simp [a]
      exact z.trans_le (Nat.zero_le _)
  rw [e]

assert_kernel_only four_z
end
end TetraStereo.Clar.TorCost.Locality
