import TetraStereo.Combinatorics.FourLawSZShiftTransfer

/-! A reference-only anchor certificate with arbitrary iteration and odd cycles. -/
namespace TetraStereo.Four.Midpoint
open Finset
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X Y : Finset (ZMod p)}
  {i j k m u v : ℕ} {P T : ℕ → Prop}

/-- The bit is true precisely for an odd number of edges. -/
inductive Walk (X : Finset (ZMod p)) (P T : ℕ → Prop) : ℕ → ℕ → Bool → Prop
  | stay {i} (a : T i) (b : C X i ≠ 0) : Walk X P T i i false
  | step {i j k b} (w : Walk X P T i j b)
      (a : T k) (c : C X k ≠ 0) (e : P (j+k+2)) : Walk X P T i k (!b)

def ratio (X Y : Finset (ZMod p)) (n : ℕ) := C Y n / C X n

theorem Walk.endpoints {b} (w : Walk X P T i j b) :
    T i ∧ C X i ≠ 0 ∧ T j ∧ C X j ≠ 0 := by
  induction w with
  | stay a c => exact ⟨a,c,a,c⟩
  | step _ a c _ ih => exact ⟨ih.1,ih.2.1,a,c⟩

theorem Walk.ratios {b} (w : Walk X P T i j b)
    (a : Aligned X Y) (vis : ∀ n, P n → Visible X Y n)
    (known : ∀ n, T n → D X n = D Y n) :
    if b then ratio X Y i * ratio X Y j = 1 else ratio X Y i = ratio X Y j := by
  induction w with
  | stay => simp
  | @step j k b old tk nz link ih =>
    obtain ⟨_,_,tj,z⟩ := old.endpoints
    have edge : ratio X Y j * ratio X Y k = 1 := by
      unfold ratio
      rw [div_mul_div_comm, ← anchors a (vis _ link) (known _ tj) (known _ tk),
        div_self (mul_ne_zero z nz)]
    cases b
    · simp only [Bool.false_eq_true, if_false] at ih
      simpa only [Bool.not_false, if_true, ih] using (show ratio X Y j * ratio X Y k = 1 from edge)
    · change ratio X Y i * ratio X Y j = 1 at ih
      have nj : ratio X Y j ≠ 0 := fun h => one_ne_zero (ih.symm.trans (by rw [h,mul_zero]))
      have eq := mul_right_cancel₀ nj (ih.trans (by rw [mul_comm];exact edge.symm) :
        ratio X Y i * ratio X Y j = ratio X Y k * ratio X Y j)
      simpa using eq

def Independent (X : Finset (ZMod p)) (i j : ℕ) : Prop :=
  B X i*C X j - B X j*C X i ≠ 0

/-- A reference vertex whose zero status is certified by a loop or by
a neighbor incident to a nonzero edge. -/
def ZeroWitness (X : Finset (ZMod p)) (P T : ℕ → Prop) (i : ℕ) : Prop :=
  P (i+i+2) ∨ ∃ j k, P (i+j+2) ∧ Walk X P T j k true

/-- A proof by closure. The predicate T may be any superset of the initial
anchors that is closed under the three allowed propagation rules. -/
def Closure (X : Finset (ZMod p)) (P : ℕ → Prop) (m : ℕ) : Prop :=
  ∀ T : ℕ → Prop,
    (∀ i, i < m → T i) →
    (∀ i, P (i+2) → T i) →
    (∀ i t, T i → P (i+t+2) → B X i ≠ 0 → C X i = 0 → ZeroWitness X P T i → T t) →
    (∀ i j t, Walk X P T i j false → P (i+t+2) → P (j+t+2) → Independent X i j → T t) →
    (∀ i j k t, Walk X P T i i true → Walk X P T j j true → Walk X P T k k true →
      P (i+t+2) → P (j+t+2) → P (k+t+2) →
      Independent X i j → Independent X i k → Independent X j k → T t) →
    T m

theorem Gap.no_closure (g : Gap X Y u v) (vis : ∀ n, P n → Visible X Y n)
    (proof : Closure X P (u+v)) : False := by
  let K (i : ℕ) := D X i = D Y i
  have a := g.toAligned
  have paths {i j b} (w : Walk X P K i j b) := w.ratios a vis (fun _ h => h)
  have marked {i} (w : Walk X P K i i true) :
      ratio X Y i = 1 ∨ ratio X Y i = -1 := by
    apply eq_or_eq_neg_of_sq_eq_sq
    rw [pow_two, one_pow]
    exact paths w
  have two {i j t} (ei : K i) (zi : C X i ≠ 0) (ej : K j) (zj : C X j ≠ 0)
      (vi : P (i+t+2)) (vj : P (j+t+2)) (det : Independent X i j)
      (eq : ratio X Y i = ratio X Y j) : K t := by
    apply add_two (c := ratio X Y i) a (vis _ vi) (vis _ vj) ei ej _ _ det
    · exact (div_mul_cancel₀ _ zi).symm
    · rw [eq];exact (div_mul_cancel₀ _ zj).symm
  apply g.firstD.2
  apply sub_eq_zero.mpr
  apply proof K
  · exact fun _ lt => g.early lt
  · intro t h
    have vt := vis _ h
    have vi : Visible X Y (0+t+2) := by rwa [zero_add]
    exact move_zero a vi a.unit (g.early (by have := g.low;omega)) (C_zero a.cx) (C_zero a.cy)
  · intro i t ki vi bi zi witness
    apply move_zero a (vis _ vi) bi ki zi
    rcases witness with loop|⟨j,k,e,w⟩
    · have l := anchors a (vis _ loop) ki ki
      rw [zi,mul_zero] at l
      exact (mul_eq_zero.mp l.symm).elim id id
    · have q : ratio X Y j * ratio X Y k = 1 := paths w
      have nj : C Y j ≠ 0 := by
        intro z
        simp [ratio,z] at q
      have l := anchors a (vis _ e) ki w.endpoints.1
      rw [zi,zero_mul] at l
      exact (mul_eq_zero.mp l.symm).resolve_right nj
  · intro i j t w vi vj det
    obtain ⟨ki,zi,kj,zj⟩ := w.endpoints
    exact two ki zi kj zj vi vj det (paths w)
  · intro i j k t wi wj wk hi hj hk ij ik jk
    obtain ⟨ki,zi,_⟩ := wi.endpoints
    obtain ⟨kj,zj,_⟩ := wj.endpoints
    obtain ⟨kk,zk,_⟩ := wk.endpoints
    by_cases aij : ratio X Y i = ratio X Y j
    · exact two ki zi kj zj hi hj ij aij
    by_cases aik : ratio X Y i = ratio X Y k
    · exact two ki zi kk zk hi hk ik aik
    apply two kj zj kk zk hj hk jk
    rcases marked wi with i1|i1 <;> rcases marked wj with j1|j1 <;>
      rcases marked wk with k1|k1 <;> first
      | exact j1.trans k1.symm
      | exact (aij (i1.trans j1.symm)).elim
      | exact (aik (i1.trans k1.symm)).elim

theorem recover_anchors (a : Aligned X Y) (vis : ∀ n, P n → Visible X Y n)
    (proof : ∀ n, Even n → 6 ≤ n → n ≤ 2*X.card → ¬P n → Closure X P (n-2)) :
    X = Y ∨ X = refl Y := by
  by_contra! bad
  obtain ⟨Z,hz,r,j,g⟩ := a.gap bad.1 bad.2
  have lift (n : ℕ) (h : P n) : Visible X Z n := by
    rcases hz with e|e
    · rw [e]; exact vis _ h
    · rw [e]; exact visible_refl _ _ (vis _ h)
  have ev : Even (r+j+2) := (g.evenU.add g.evenV).add (by decide)
  have := g.low
  have := g.order
  have := g.high
  have h := proof _ ev (by omega) (by omega) (fun he => g.missing (lift _ he))
  rw [Nat.add_sub_cancel] at h
  exact g.no_closure lift h

assert_kernel_only Walk.ratios
assert_kernel_only Gap.no_closure
assert_kernel_only recover_anchors

end
end TetraStereo.Four.Midpoint
