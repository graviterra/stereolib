import TetraStereo.Combinatorics.UniversalMolClarSixPureFamily

/-! # The all-equal spin word on the remaining three rows

The Q-R relative phase is fixed. Unless Q and R cancel, the
norm of the sum P+Q+R therefore reduces either P comparison
to at most two possibilities.
-/
namespace TetraStereo.Clar.Patch50.Rigidity
open Finset Six.Phases Matching
open scoped Classical ComplexConjugate
noncomputable section

variable {a f g : Coeff50} {F : Set Coeff50} {t : Drawing50}

def combined (f : Coeff50) := f Q + f R

theorem total_as_sum {I : Type*} [Fintype I] {E : I → I → Prop} (f : Coeff E)
    (s : Fintype (Drawing E)) : signal E f (fun _ => false) = ∑ p ∈ @univ (Drawing E) s, f p := by
  rw [total_reading]
  apply sum_congr _ (fun _ _ => rfl)
  exact congrArg (@univ (Drawing E)) (Subsingleton.elim _ _)

theorem Family.total (h : Family a F) (e : ¬Splits F) (x : f ∈ F) :
    signal G.edge f (fun _ => false) = f P + combined f := by
  rw [total_as_sum _ (inferInstance : Fintype Drawing50)]
  have k : P ∉ ({Q,R} : Finset Drawing50) := by simp [pq,pr]
  rw [←sum_subset (subset_univ ({P,Q,R} : Finset Drawing50)),sum_insert k,sum_pair qr]
  · rfl
  intro u _ n
  simp only [mem_insert,mem_singleton,not_or] at n
  exact (h.lengths.zero x).mpr (h.no_others e _ n.1 n.2.1 n.2.2)

theorem Family.compare (h : Family a F) (e : ¬Splits F) (x : f ∈ F) (y : g ∈ F)
    (l : t = Q ∨ t = R) :
    combined g * conj (g t) = combined f * conj (f t) := by
  have k (p) (w : p = Q ∨ p = R) : edge g p t = edge f p t := by
    rcases w with rfl|rfl <;> rcases l with rfl|rfl
    · exact h.lengths.self _ _ y _ x
    · exact h.branch e _ y _ x
    · exact (h.branch e).swap _ y _ x
    exact h.lengths.self _ _ y _ x
  rw [combined,combined,add_mul,add_mul]
  exact congrArg₂ (· + ·) (k Q (.inl rfl)) (k R (.inr rfl))

theorem Family.norm (h : Family a F) (e : ¬Splits F) (x : f ∈ F) (y : g ∈ F) :
    Complex.normSq (combined g) = Complex.normSq (combined f) := by
  apply Complex.ofReal_injective
  rw [←Six.Pure.square_norm,←Six.Pure.square_norm,square,square]
  have k (a : Coeff50) : conj (combined a) = conj (a Q) + conj (a R) := map_add _ _ _
  rw [k g,k f,mul_add,mul_add,h.compare e x y (Or.inl rfl),h.compare e x y (Or.inr rfl)]

theorem Family.binary (h : Family a F) (e : ¬Splits F) (x : f ∈ F)
    (n : combined f ≠ 0) (l : t = Q ∨ t = R) : Two F P t := by
  let d := combined f * conj (combined f)
  have nz : d ≠ 0 := mul_ne_zero n (by simp [n])
  let w := f P * conj (combined f)
  let u := combined f * conj (f t)
  refine ⟨w * u / d,conj w * u / d,fun g y => ?_⟩
  have k := h.norm e x y
  have a : Complex.normSq (f P + combined f) = Complex.normSq (g P + combined g) := by
    rw [←h.total e x,←h.total e y,(h _ x).flip.link (h _ y)]
  have s := Comparison.edge_choice ((h.lengths _ x P).trans (h.lengths _ y P).symm) k.symm a
  have form : edge g P t * d = g P * conj (combined g) * u := by
    have j : d = combined g * conj (combined g) := by
      change square (combined f) = square (combined g)
      rw [Six.Pure.square_norm,Six.Pure.square_norm,k]
    unfold u
    rw [j,←h.compare e x y l,edge]
    ring
  exact s.imp
    (fun z => (eq_div_iff nz).mpr (form.trans (congrArg (· * u) z)))
    (fun z => (eq_div_iff nz).mpr (form.trans (congrArg (· * u) z)))

assert_kernel_only Family.binary
end
end TetraStereo.Clar.Patch50.Rigidity
