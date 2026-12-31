import TetraStereo.Engine.RingContactJoint
import TetraStereo.Engine.RingContactSupport
import TetraStereo.Engine.RingContactOrder

/-!
# Testing every sample by chords

Fixing the mean of one signal, every sample's other signal is bracketed
by two samples with at most two states each. No extremal states of the
whole system are required. This yields an exact check of answer inclusion
on one common generating sample, even with nonmonotone endpoints.
-/
set_option autoImplicit false
namespace TetraStereo.Engine.RingContactWitness
open RingContactRange
noncomputable section

private theorem nonnegative_site {n : ℕ} (f w : Fin n → ℝ) (nn : ∀ i, 0 ≤ w i)
    (norm : ∑ i, w i = 1) (zero : ∑ i, w i*f i = 0) :
    ∃ i, 0 < w i ∧ 0 ≤ f i := by
  by_contra! nope
  have pos : ∃ i, 0 < w i := by
    by_contra! h
    have hx := Finset.sum_eq_zero (s := Finset.univ) (fun i _ => le_antisymm (h i) (nn i))
    linarith only [hx,norm]
  obtain ⟨k,hk⟩ := pos
  have bad : ∑ i, w i*f i < ∑ _i : Fin n, (0:ℝ) := by
    apply Finset.sum_lt_sum
    · intro i _
      rcases (nn i).eq_or_lt with z|p
      · rw [← z,zero_mul]
      · exact (mul_neg_of_pos_of_neg p (nope i p)).le
    · exact ⟨k,Finset.mem_univ _,mul_neg_of_pos_of_neg hk (nope k hk)⟩
  simp [zero] at bad

private theorem centered {n : ℕ} (f h w : Fin n → ℝ) (nn : ∀ i, 0 ≤ w i)
    (norm : ∑ i, w i = 1) (zf : ∑ i, w i*f i = 0) (zh : ∑ i, w i*h i = 0) :
    ∃ i j t, unit t ∧ seg (f i) (f j) t = 0 ∧ seg (h i) (h j) t ≤ 0 := by
  classical
  by_contra! nope
  have pos (j) (eq : f j = 0) : 0 < h j := by
    simpa [seg] using nope j j 0 ⟨le_rfl,zero_le_one⟩ (by simp [seg,eq])
  let A := Finset.univ.filter (fun i => 0 < w i ∧ f i < 0)
  by_cases has : A.Nonempty
  · obtain ⟨i,hi,hi'⟩ := A.exists_max_image (fun j => h j / f j) has
    have fi := (Finset.mem_filter.mp hi).2.2
    let m := h i / f i
    have eq : m * f i = h i := div_mul_cancel₀ _ fi.ne
    have strict (j) (p : 0 ≤ f j) : m * f j < h j := by
      obtain ⟨t,ht,e⟩ := interpolate fi.le p
      have good := nope i j t ht e
      by_contra! bad
      unfold seg at e good
      linarith only [good,mul_le_mul_of_nonneg_left bad ht.1,
        congrArg (fun x => m*x) e,congrArg (fun x => (1-t)*x) eq]
    have bad : ∑ j, w j*(m*f j) < ∑ j, w j*h j := by
      apply Finset.sum_lt_sum
      · intro j _
        rcases (nn j).eq_or_lt with z|p
        · rw [← z,zero_mul,zero_mul]
        apply mul_le_mul_of_nonneg_left _ p.le
        rcases lt_or_ge (f j) 0 with neg|ge
        · exact (div_le_iff_of_neg neg).mp (hi' j
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _,p,neg⟩))
        · exact (strict j ge).le
      · obtain ⟨j,p,g⟩ := nonnegative_site f w nn norm zf
        exact ⟨j,Finset.mem_univ _,mul_lt_mul_of_pos_left (strict j g) p⟩
    simp only [mul_left_comm (w _) m,← Finset.mul_sum,zf,mul_zero,zh,lt_self_iff_false] at bad
  · obtain ⟨j,p,g⟩ := nonnegative_site (fun i => -h i) w nn norm
      (by simp [Finset.sum_neg_distrib,zh])
    have all (i) : 0 ≤ w i * f i := by
      rcases (nn i).eq_or_lt with z|u
      · rw [← z,zero_mul]
      apply mul_nonneg u.le
      exact le_of_not_gt fun neg => has ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,neg⟩⟩
    have a : w j * f j ≤ ∑ i, w i * f i :=
      Finset.single_le_sum (f := fun i => w i*f i) (fun i _ => all i) (Finset.mem_univ j)
    have b := (mul_eq_zero.mp (le_antisymm (a.trans zf.le) (all j))).resolve_left p.ne'
    linarith only [pos j b,g]

private theorem subtract_mean {n : ℕ} (w f : Fin n → ℝ) (norm : ∑ i, w i = 1) :
    ∑ i, w i * (f i - ∑ j, w j*f j) = 0 := by
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,norm,one_mul,sub_self]

theorem below {n : ℕ} (w f h : Fin n → ℝ) (nn : ∀ i, 0 ≤ w i) (norm : ∑ i, w i = 1) :
    ∃ i j t, unit t ∧ seg (f i) (f j) t = ∑ k, w k * f k ∧
      seg (h i) (h j) t ≤ ∑ k, w k * h k := by
  obtain ⟨i,j,t,u,e,g⟩ := centered _ _ _ nn norm (subtract_mean w f norm) (subtract_mean w h norm)
  unfold seg at e g
  exact ⟨i,j,t,u,by unfold seg; linarith only [e],by unfold seg; linarith only [g]⟩

variable {X Y : Type*}

/-- Candidate answers have interval fibers for the second experiment only.
Nothing about the shape of the first answer map is needed. -/
def Intervals (B : Y → ℝ → Prop) : Prop :=
  ∀ y a b c, a ≤ b → b ≤ c → B y a → B y c → B y b

def All (F H : X → ℝ) (A B : Y → ℝ → Prop) : Prop :=
  ∀ (n : ℕ) (x : Fin n → X) (w : Fin n → ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
    ∀ y, A y (∑ i, w i * F (x i)) → B y (∑ i, w i * H (x i))

def Pairs (F H : X → ℝ) (A B : Y → ℝ → Prop) : Prop :=
  ∀ a b t, unit t → ∀ y, A y (seg (F a) (F b) t) → B y (seg (H a) (H b) t)

theorem chords {F H : X → ℝ} {A B : Y → ℝ → Prop} (conv : Intervals B) :
    All F H A B ↔ Pairs F H A B := by
  constructor
  · intro all a b t ht y
    let x : Fin 2 → X := fun i => if i=0 then a else b
    let w : Fin 2 → ℝ := fun i => if i=0 then 1-t else t
    have nn : ∀ i, 0 ≤ w i := by
      intro i
      unfold w
      split
      · exact sub_nonneg.mpr ht.2
      · exact ht.1
    have norm : ∑ i, w i = 1 := by simp [w,Fin.sum_univ_two]
    simpa [x,w,seg,Fin.sum_univ_two] using all 2 x w nn norm y
  · intro test n x w nn norm y yes
    obtain ⟨i,j,t,ht,e,g⟩ := below w (fun i => F (x i)) (fun i => H (x i)) nn norm
    obtain ⟨k,l,u,hu,e',g'⟩ := below w (fun i => F (x i)) (fun i => -H (x i)) nn norm
    have high : ∑ i, w i * H (x i) ≤ seg (H (x k)) (H (x l)) u := by
      simp only [seg,mul_neg,Finset.sum_neg_distrib] at g'
      unfold seg
      linarith only [g']
    exact conv y _ _ _ g high (test (x i) (x j) t ht y (e.symm ▸ yes))
      (test (x k) (x l) u hu y (e'.symm ▸ yes))

variable {J : X → Bool} {F H : X → ℝ}

theorem mixture {p a b t : ℝ} (ha : possible J H p a) (hb : possible J H p b) (ht : unit t) :
    possible J H p (seg a b t) := by
  obtain ⟨n,x,w,nn,norm,g,e⟩ := ha
  obtain ⟨m,y,v,nn',norm',g',e'⟩ := hb
  let z : Fin (n+m) → X := Fin.addCases x y
  let u : Fin (n+m) → ℝ := Fin.addCases (fun i => (1-t)*w i) (fun j => t*v j)
  refine ⟨_,z,u,?_,?_,?_,?_⟩
  · intro i
    refine Fin.addCases (motive := fun i => 0 ≤ u i) (fun k => ?_) (fun k => ?_) i
    · simpa [u] using mul_nonneg (sub_nonneg.mpr ht.2) (nn k)
    · simpa [u] using mul_nonneg ht.1 (nn' k)
  · simp [Fin.sum_univ_add,u,← Finset.mul_sum,norm,norm']
  · simp [Fin.sum_univ_add,u,z,mul_assoc,← Finset.mul_sum,g,g']
    ring
  · simp [Fin.sum_univ_add,u,z,mul_assoc,← Finset.mul_sum,e,e',seg]

/-- The observation band is centered at the sample mean plus an optional
fixed offset. The offsets can be universally quantified for bounded errors. -/
def answer (J : X → Bool) (H : X → ℝ) (e d p m : ℝ) :=
  fits J H p (m+d-e) (m+d+e)

theorem intervals (J : X → Bool) (H : X → ℝ) (e d : ℝ) :
    Intervals (answer J H e d) := by
  rintro p a b c ab bc ⟨l,hl,l₁,l₂⟩ ⟨u,hu,u₁,u₂⟩
  rcases le_or_gt (b+d-e) l with ge|lt
  · exact ⟨l,hl,ge,by linarith only [l₂,ab]⟩
  obtain ⟨t,ht,eq⟩ := interpolate lt.le (show b+d-e ≤ u by linarith only [bc,u₁])
  exact ⟨_,mixture hl hu ht,eq.ge,by linarith only [eq,l₁,l₂]⟩

theorem all_bands (J : X → Bool) (F H : X → ℝ) (u v d k : ℝ) :
    All F H (answer J F u d) (answer J H v k) ↔
    Pairs F H (answer J F u d) (answer J H v k) :=
  chords (intervals J H v k)

/-- Removes the slope and attainment hypotheses from the pair reduction. -/
theorem exact_pairs (J : X → Bool) (F H : X → ℝ) :
    RingContactJoint.Dominates J F H ↔ RingContactJoint.OnPairs J F H := by
  have h : Intervals (possible J H) := by
    intro p a b c ab bc ha hc
    obtain ⟨t,ht,e⟩ := interpolate ab bc
    exact e ▸ mixture ha hc ht
  exact ⟨RingContactJoint.onPairs_of_dominates,fun test =>
    (chords (F := F) (H := H) (A := possible J F) h).mpr (fun a b t u y => test a b t y u)⟩

/-- One alternative explanation of a reading, using at most three structures.
Repeated structures and zero coefficients are allowed. -/
def Three (J : X → Bool) (H : X → ℝ) (e d p m : ℝ) : Prop :=
  ∃ i j k : X, J i = J j ∧ ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a+b+c = 1 ∧
    a*bit J i + b*bit J j + c*bit J k = p ∧
    m+d-e ≤ a*H i + b*H j + c*H k ∧ a*H i + b*H j + c*H k ≤ m+d+e

theorem answer_iff {e d p m : ℝ} :
    answer J H e d p m ↔ Three J H e d p m := by
  constructor
  · rintro ⟨y,hy,l,u⟩
    obtain ⟨i,j,k,e',a,b,c,ha,hb,hc,hw,hp,rfl⟩ :=
      (RingContactSupport.attainable_iff J H p y).mp hy
    exact ⟨i,j,k,e',a,b,c,ha,hb,hc,hw,hp,l,u⟩
  · rintro ⟨i,j,k,e',a,b,c,ha,hb,hc,hw,hp,l,u⟩
    exact ⟨_,(RingContactSupport.attainable_iff J H p _).mpr
      ⟨i,j,k,e',a,b,c,ha,hb,hc,hw,hp,rfl⟩,l,u⟩

/-- Exact containment test. Only two states generate the paired observations.
Each candidate explanation may independently use up to three states. -/
theorem two_three (J : X → Bool) (F H : X → ℝ) (u v d k : ℝ) :
    All F H (answer J F u d) (answer J H v k) ↔
    Pairs F H (Three J F u d) (Three J H v k) := by
  rw [all_bands]
  unfold Pairs
  simp only [answer_iff]

/-- Without any attainment hypothesis, two three-state explanations suffice
to test whether population fractions can give a common observation. -/
theorem common_reading (J : X → Bool) (H : X → ℝ) (v p q : ℝ) :
    RingContactOrder.shares J H v p q ↔ ∃ y, Three J H v 0 p y ∧ Three J H v 0 q y := by
  simp only [← answer_iff,answer,add_zero,RingContactOrder.shares]

assert_kernel_only below
assert_kernel_only chords
assert_kernel_only mixture
assert_kernel_only intervals
assert_kernel_only all_bands
assert_kernel_only exact_pairs
assert_kernel_only answer_iff
assert_kernel_only two_three
assert_kernel_only common_reading
end
end TetraStereo.Engine.RingContactWitness
