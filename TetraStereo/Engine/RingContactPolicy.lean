import TetraStereo.Engine.RingContactLimit

/-!
# A lower bound for fully sequential ratios

A policy chooses its next ratio from the exact preceding answers. Each
denominator must be positive on every nonzero nonnegative vector. There
is no regularity or finite-menu hypothesis on the policy. For k preceding
queries and a final query, n ≥ k+3 candidates suffice for a collision
with a target of support at most k+1.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingContactPolicy
open RingContactOdd RingContactLimit RingContactSequential
variable {n k : ℕ}

structure Probe (n : ℕ) where
  num : V n →ₗ[ℝ] ℝ
  den : V n →ₗ[ℝ] ℝ
  pos : ∀ x, Mass x → 0 < den x

def answer (w : Probe n) (x : V n) := w.num x / w.den x

inductive Plan (n : ℕ) : ℕ → Type
  | start : Plan n 0
  | ask {k : ℕ} (prev : Plan n k) (next : List ℝ → Probe n) : Plan n (k+1)

def history : {k : ℕ} → Plan n k → V n → List ℝ
  | _,.start,_ => []
  | _,.ask prev next,x =>
    let h := history prev x
    answer (next h) x :: h

def stack (a : V n →ₗ[ℝ] ℝ) (B : V n →ₗ[ℝ] V k) : V n →ₗ[ℝ] V (k+1) where
  toFun v := Fin.cons (a v) (B v)
  map_add' v w := by funext i; cases i using Fin.cases <;> simp
  map_smul' c v := by funext i; cases i using Fin.cases <;> simp

theorem unpack {a : V n →ₗ[ℝ] ℝ} {B : V n →ₗ[ℝ] V k} {x y : V n}
    (h : stack a B x = stack a B y) : a x = a y ∧ B x = B y := by
  refine ⟨congrFun h 0,?_⟩
  funext i
  simpa [stack] using congrFun h i.succ

theorem linearize (P : Plan n k) (x : V n) (hx : Mass x) :
    ∃ B : V n →ₗ[ℝ] V k, B x = 0 ∧ ∀ p, Mass p → B p = 0 → history P p = history P x := by
  induction P with
  | start => exact ⟨0,rfl,fun _ _ _ => rfl⟩
  | ask prev next ih =>
    obtain ⟨B,b,e⟩ := ih
    let z := next (history prev x)
    let h := z.num - answer z x • z.den
    have hz : h x = 0 := by
      simp [h,answer,div_mul_cancel₀ _ (z.pos x hx).ne']
    have eq : stack h B x = 0 := by
      funext i
      cases i using Fin.cases <;> simp [stack,hz,b]
    refine ⟨_,eq,fun p hp he => ?_⟩
    obtain ⟨h1,h2⟩ := unpack (he.trans eq.symm)
    rw [hz] at h1
    have t : answer z p = answer z x :=
      (div_eq_iff (z.pos p hp).ne').mpr (sub_eq_zero.mp h1)
    simp only [history,e p hp (h2.trans b)]
    exact congrArg (fun y => y :: history prev x) t

theorem rescale (P : Plan n k) (p : V n) (c : ℝ) (hc : 0 < c) :
    history P (c • p) = history P p := by
  induction P with
  | start => rfl
  | ask prev next ih =>
    simp [history,ih,answer,mul_div_mul_left _ _ hc.ne']

theorem sharp (P : Plan n k) (next : List ℝ → Probe n) (dim : k + 2 < n) :
    ∃ p r, Prob p ∧ Prob r ∧ Few (k+1) p ∧ p ≠ r ∧
      history (.ask P next) p = history (.ask P next) r := by
  let x : V n := fun _ => 1
  have mx : Mass x := ⟨fun _ => zero_le_one, fun e =>
    one_ne_zero (congrFun e (⟨0,by omega⟩ : Fin n))⟩
  obtain ⟨B,b,he⟩ := linearize P x mx
  let z := next (history P x)
  let A := stack z.den B
  have ha : Responsive A := by
    intro v mv eq
    exact (z.pos v mv).ne' (congrFun eq 0)
  obtain ⟨u,v,mu,mv,small,ne,au,av,eg⟩ :=
    limit ha dim z.num x (fun _ => one_pos)
  obtain ⟨du,bu⟩ := unpack au
  obtain ⟨dv,bv⟩ := unpack av
  have ans : answer z u = answer z v := by rw [answer,answer,eg,du,dv]
  have same : history (.ask P next) u = history (.ask P next) v := by
    simp only [history,he u mu (bu.trans b),he v mv (bv.trans b)]
    exact congrArg (fun y => y :: history P x) ans
  let c := fun p : V n => (∑ i, p i)⁻¹
  have pos (p : V n) (h : Mass p) : 0 < c p := by
    apply inv_pos.mpr
    simpa [meter] using meter_pos (a := fun _ => 1) (fun _ => one_pos) h
  have unit (p : V n) (h : Mass p) : Prob (c p • p) := by
    refine ⟨fun i => mul_nonneg (pos p h).le (h.1 i), ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    exact inv_mul_cancel₀ (inv_pos.mp (pos p h)).ne'
  refine ⟨_,_,unit u mu,unit v mv,?_,?_,?_⟩
  · obtain ⟨s,hs,hu⟩ := small
    exact ⟨s,hs,fun i hi => by simp [hu i hi]⟩
  · intro eq
    have t := congrArg z.den eq
    rw [map_smul,map_smul,du,dv] at t
    have cc := (smul_left_injective ℝ (z.pos x mx).ne') t
    rw [cc] at eq
    exact ne ((smul_right_injective _ (pos v mv).ne') eq)
  · rw [rescale _ _ _ (pos u mu),rescale _ _ _ (pos v mv),same]

assert_kernel_only linearize
assert_kernel_only rescale
assert_kernel_only sharp
end TetraStereo.Engine.RingContactPolicy
end
