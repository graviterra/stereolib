import TetraStereo.Combinatorics.UniversalMolClarHinge
import TetraStereo.Combinatorics.UniversalMolClarPairs38

/-! # A single invisible direction, but at most two pure choices -/
namespace TetraStereo.Clar.Patch38
open Matching Columns MvPolynomial
open scoped Classical ComplexConjugate
noncomputable section
variable {a b t : Coeff G.edge} {x : Bits Idx}

theorem vanish (h : EqualZ a b) (i : Draw) (z : a i = 0) : b i = 0 :=
  Complex.normSq_eq_zero.mp ((h.lengths chart i).symm.trans (Complex.normSq_eq_zero.mpr z))

theorem decode (h : EqualZ a b) :
    EqualAll a b ↔ dot (a p) (a q) = dot (b p) (b q) := by
  rw [h.decode chart loss,pair_pq,pair_pq]

structure Gap (a b : Coeff G.edge) : Prop where
  equal : EqualZ a b
  varies : ¬ EqualAll a b

theorem Gap.flip (h : Gap a b) : Gap b a := ⟨h.equal.flip,fun e => h.varies (Eq.symm e)⟩

theorem Gap.change (h : Gap a b) :
    dot (a p) (a q) ≠ dot (b p) (b q) :=
  fun e => h.varies ((decode h.equal).mpr e)

theorem Gap.active (h : Gap a b) : a p ≠ 0 ∧ a q ≠ 0 ∧ a r ≠ 0 ∧ a s ≠ 0 := by
  have e : dot (a r) (a s) ≠ dot (b r) (b s) := by
    intro g
    have v := h.equal.split loss
    rw [pair_pq,pair_pq,pair_rs,pair_rs,g] at v
    exact h.change (add_right_cancel v)
  exact ⟨fun z => h.change (by simp [dot,z,vanish h.equal p z]),
    fun z => h.change (by simp [dot,z,vanish h.equal q z]),
    fun z => e (by simp [dot,z,vanish h.equal r z]),
    fun z => e (by simp [dot,z,vanish h.equal s z])⟩

theorem Gap.reference (h : Gap a b) :
    ∃ w : Draw, a w ≠ 0 ∧ ∀ t, EqualZ a t →
      dot (a p) (a w) = dot (t p) (t w) ∧ dot (a q) (a w) = dot (t q) (t w) := by
  by_cases z : a u = 0
  · exact ⟨r,h.active.2.2.1,fun _ k => ⟨data_pr k,data_qr k z (vanish k _ z)⟩⟩
  exact ⟨u,z,fun _ k => ⟨data_pu k,data_qu k⟩⟩

theorem Gap.two (h : Gap a b) (k : EqualZ a t) : EqualAll a t ∨ EqualAll b t := by
  by_cases g : EqualAll a t
  · exact .inl g
  obtain ⟨w,nw,rw⟩ := h.reference
  have eq {f : Coeff G.edge} (v : Gap a f) :
      (Complex.normSq (a w) : ℂ) * (dot (a p) (a q) + dot (f p) (f q)) =
        dot (a p) (a w) * dot (a q) (a w) :=
    dot_sum (v.equal.lengths chart _) (v.equal.lengths chart _) (v.equal.lengths chart _)
      (rw f v.equal).1 (rw f v.equal).2 nw v.change
  exact .inr ((decode (h.equal.flip.link k)).mpr (add_left_cancel
    (mul_left_cancel₀ (by simp [nw]) ((eq h).trans (eq ⟨k,g⟩).symm))))

theorem Gap.nonreal (h : Gap a b) : bar (wave a) ≠ wave a := by
  intro f
  have real (i : Draw) : conj (a i) = a i := by
    obtain ⟨z,hz⟩ := isolate_value chart i
    have k : eval (pt z) (wave a) = a i := by
      change outcomes (wave a) z = _
      rw [wave_eval,hz]
    rw [←k,←evalBar (realGrid (point_grid _)),f]
  obtain ⟨w,nw,rw⟩ := h.reference
  exact h.change (dot_rigid (h.equal.lengths chart _) (h.equal.lengths chart _)
    (h.equal.lengths chart _) (rw b h.equal).1 (rw b h.equal).2 nw (real p) (real w))

theorem Gap.unique (h : Gap a b) (ha : Based (pt x) (wave a))
    {f : Poly (Sites Idx)} (hf : Based (pt x) f) (e : normSq f = normSq (wave a)) :
    f = wave a ∨ f = bar (wave a) :=
  pq.only_conjugate chart h.active.1 h.active.2.1 ha hf e

assert_kernel_only Gap.active
assert_kernel_only Gap.two
assert_kernel_only Gap.nonreal
assert_kernel_only Gap.unique
end
end TetraStereo.Clar.Patch38
