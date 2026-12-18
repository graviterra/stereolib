import TetraStereo.Combinatorics.UniversalMolClarXYZSize

/-! # Simultaneous control of the sum and difference of two single tags -/
namespace TetraStereo.Clar.XYZ
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {c : Chart E} {S : Finset (Pair E)}
  {v u a b : I} {y z : Bits I} {A : Pair E → ℂ} {ε : ℝ}
variable {m : ℂ} {t : I}

theorem Oppose.back (o : Oppose c S v b y z m) (n : m ≠ 0) :
    Oppose c S v b z y m⁻¹ := by
  intro s d hd p
  rw [o s d hd p,←mul_assoc]
  cases s <;> simp [n]

theorem Below.exchange (h : Below c S v a t) (k : Rim c S v a b)
    (g : Covered c S) (z : Bits I) :
    ∃ q ≠ 0, Oppose c S v b (toggle z t a) z q := by
  by_cases m : Both S v b
  · obtain ⟨⟨f,u⟩,_⟩ := h.active k g m
    exact h.opposite k g u z
  unfold Both at m
  push Not at m
  obtain ⟨s,e⟩ := m
  obtain ⟨q,nq,r⟩ := h.move k g z (!s)
  refine ⟨if s then q else -q,by split <;> simp [nq],fun d => ?_⟩
  by_cases l : d = s
  · subst d; exact fun i hi p => (e i hi p).elim
  have eq : d = (!s) := (show ∀ x y : Bool, x ≠ y → x = !y by decide) _ _ l
  subst d
  cases s <;> simpa using r

def Joint (c : Chart E) (S : Finset (Pair E)) (A : Pair E → ℂ) (v b : I) (z : Bits I) (ε : ℝ) :=
  ‖bothSum c S A v b z‖ ≤ ε ∧ ‖bothSub c S A v b z‖ ≤ ε

theorem Top.joint (k : Top c S v u a b) (g : Covered c S) (h : Below c S v a t)
    (r : Within c S A ε) (e : z (.inl a) = z (.inr u)) : Joint c S A v b z ε := by
  have l := (k.estimate g r e).2
  refine ⟨l,?_⟩
  by_cases m : Both S v b
  · obtain ⟨x,p,q,f,nf,o⟩ := k.second g h m z
    rw [←o.difference nf]
    exact (k.estimate g r (p.trans (e.trans q.symm))).2
  unfold Both at m
  push Not at m
  obtain ⟨s,n⟩ := m
  have empty : single c S A v b s z = 0 :=
    sum_eq_zero fun d hd => (n d (mem_filter.mp hd).1 (mem_filter.mp hd).2).elim
  cases s <;> simpa [bothSum,bothSub,empty] using l

theorem Top.across (k : Top c S v u a b) (g : Covered c S) (h : Below c S v a t)
    (r : Within c S A ε) (z : Bits I) : Joint c S A v b z ε := by
  by_cases e : z (.inl a) = z (.inr u)
  · exact k.joint g h r e
  have n := (show ∀ x y : Bool, x ≠ y → x = !y by decide) _ _ e
  have ne : u ≠ t := by
    intro eq
    have d := k.west.symm.trans ((congrArg _ eq).trans h.pos)
    simp [Hex.west,north,south] at d
  have f := k.joint (z := toggle z t a) g h r (by simp [toggle,turn,n,ne])
  obtain ⟨q,nq,p⟩ := h.exchange k.toRim g z
  rw [Joint,p.difference nq,←(p.back nq).difference (inv_ne_zero nq)] at f
  exact ⟨f.2,f.1⟩

assert_kernel_only Below.exchange
assert_kernel_only Top.across
end
end TetraStereo.Clar.XYZ
