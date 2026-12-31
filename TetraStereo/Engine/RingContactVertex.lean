import TetraStereo.Engine.RingContactLaw
import TetraStereo.Engine.RingContactWitness

/-!
# A single occupied label

At a pure state, unique recovery is equivalent to exclusion from the convex
hull of all other labels. Distinct labels with identical coordinates are
retained. No closure of the hull or compactness assumption is used.
-/
set_option autoImplicit false
namespace TetraStereo.Engine.RingContactVertex
open RingContactAffine RingContactLaw RingContactRange
noncomputable section
variable {X : Type*} {F H : X → ℝ} {μ : Law X} {a : X}

/-- The signal pair of a label has no explanation supported on other labels. -/
def Vertex (F H : X → ℝ) (a : X) : Prop :=
  ¬ ∃ ν : Law X, Supported ν (fun x => x ≠ a) ∧ ν.mean F = F a ∧ ν.mean H = H a

private theorem mean_at {g : X → ℝ} {c : ℝ}
    (h : ∀ x, Positive μ x → g x = c) : μ.mean g = c := by
  have term (i) : μ.weight i * g (μ.site i) = μ.weight i * c := by
    rcases (μ.nonneg i).eq_or_lt with z|p
    · rw [← z,zero_mul,zero_mul]
    rw [h _ ⟨i,p,rfl⟩]
  simp only [Law.mean,term,← Finset.sum_mul,μ.total,one_mul]

private theorem single_mean (h : Supported μ (fun x => x = a)) (g : X → ℝ) :
    μ.mean g = g a := mean_at fun x hx => congrArg g (h x hx)

/-- Remove all occurrences of a, preserving every moment equal to its value at a. -/
private theorem remove_label (ν : Law X) (bad : ¬ Supported ν (fun x => x = a)) :
    ∃ ξ : Law X, Supported ξ (fun x => x ≠ a) ∧
      ∀ g : X → ℝ, ν.mean g = g a → ξ.mean g = g a := by
  classical
  unfold Supported at bad
  push Not at bad
  obtain ⟨x,⟨j,p,rfl⟩,ne⟩ := bad
  let w := fun i => if ν.site i = a then 0 else ν.weight i
  let m := ∑ i, w i
  have nn (i) : 0 ≤ w i := by
    unfold w
    split
    · exact le_rfl
    · exact ν.nonneg i
  have hm : 0 < m := lt_of_lt_of_le (show 0 < w j by simpa [w,ne] using p)
    (Finset.single_le_sum (fun i _ => nn i) (Finset.mem_univ j))
  let ξ : Law X := ⟨ν.size,ν.site,fun i => m⁻¹ * w i,
    fun i => mul_nonneg (inv_nonneg.mpr hm.le) (nn i),
    by rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hm.ne'⟩
  refine ⟨ξ,?_,?_⟩
  · rintro _ ⟨i,pos,rfl⟩ eq
    change ν.site i = a at eq
    change 0 < m⁻¹ * w i at pos
    simp [w,eq] at pos
  intro g e
  have term (i) : w i * (g (ν.site i) - g a) =
      ν.weight i * (g (ν.site i) - g a) := by
    by_cases eq : ν.site i = a <;> simp [w,eq]
  have zero : ∑ i, w i * (g (ν.site i) - g a) = 0 := by
    unfold Law.mean at e
    simp only [term,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,ν.total,one_mul,e,sub_self]
  have cent : ∑ i, ξ.weight i * (g (ξ.site i) - g a) = 0 := by
    change ∑ i, m⁻¹ * w i * (g (ν.site i) - g a) = 0
    rw [show (fun i => m⁻¹ * w i * (g (ν.site i) - g a)) =
      (fun i => m⁻¹ * (w i * (g (ν.site i) - g a))) from funext fun i => mul_assoc ..,
      ← Finset.mul_sum,zero,mul_zero]
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,ξ.total,one_mul,
    sub_eq_zero] at cent
  exact cent

theorem vertex_iff (ha : Supported μ (fun x => x = a)) :
    Determines F H μ ↔ Vertex F H a := by
  classical
  constructor
  · rintro good ⟨ν,out,hf,hh⟩
    let g : X → ℝ := fun x => if x = a then 1 else 0
    have zero : ν.mean g = 0 := mean_at fun x h => if_neg (out x h)
    have e := good ν (hf.trans (single_mean ha F).symm)
      (hh.trans (single_mean ha H).symm) g
    rw [zero,single_mean ha g] at e
    simp [g] at e
  · intro vert ν hf hh g
    have stay : Supported ν (fun x => x = a) := by
      by_contra bad
      obtain ⟨ξ,out,k⟩ := remove_label ν bad
      exact vert ⟨ξ,out,k F (hf.trans (single_mean ha F)),k H (hh.trans (single_mean ha H))⟩
    exact (single_mean stay g).trans (single_mean ha g).symm

assert_kernel_only vertex_iff

/-- For centered data, remove one occupied pivot, find a chord with zero
cross product on the opposite side of the origin, and interpolate back.
The pivot retains positive weight in the resulting triangle. -/
private theorem pivot {n : ℕ} (f h w : Fin n → ℝ) (nn : ∀ i, 0 ≤ w i)
    (zf : ∑ i, w i*f i = 0) (zh : ∑ i, w i*h i = 0)
    (k : Fin n) (p : 0 < w k) (nz : f k ≠ 0) :
    ∃ i j a b c, 0 ≤ a ∧ 0 ≤ b ∧ 0 < c ∧ a+b+c = 1 ∧
      a*f i+b*f j+c*f k = 0 ∧ a*h i+b*h j+c*h k = 0 := by
  let d := fun i => f k*h i - h k*f i
  let q := fun i => f k*f i
  have zd : ∑ i, w i*d i = 0 := by
    simp only [d,mul_sub,mul_left_comm (w _) (f k),mul_left_comm (w _) (h k),
      Finset.sum_sub_distrib,← Finset.mul_sum,zf,zh,mul_zero,sub_self]
  have zq : ∑ i, w i*q i = 0 := by
    simp only [q,mul_left_comm (w _) (f k),← Finset.mul_sum,zf,mul_zero]
  let u := fun i => w i - (if i = k then w k else 0)
  have nu (i) : 0 ≤ u i := by
    by_cases e : i = k
    · simp [u,e]
    · simpa [u,e] using nn i
  have sub (g : Fin n → ℝ) : ∑ i, u i*g i = (∑ i, w i*g i) - w k*g k := by
    simp [u,sub_mul,ite_mul,Finset.sum_sub_distrib]
  have qpos : 0 < q k := mul_self_pos.mpr nz
  have neg : ∑ i, u i*q i < 0 := by
    rw [sub,zq,zero_sub]
    exact neg_neg_of_pos (mul_pos p qpos)
  let m := ∑ i, u i
  have pos : 0 < m := by
    by_contra! bad
    have zero (i) : u i = 0 := le_antisymm
      ((Finset.single_le_sum (fun j _ => nu j) (Finset.mem_univ i)).trans bad) (nu i)
    simp [zero] at neg
  let v := fun i => m⁻¹ * u i
  have nv (i) : 0 ≤ v i := mul_nonneg (inv_nonneg.mpr pos.le) (nu i)
  have norm : ∑ i, v i = 1 := by
    unfold v
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ pos.ne'
  have scale (g : Fin n → ℝ) : ∑ i, v i*g i = m⁻¹*(∑ i, u i*g i) := by
    simp only [v,mul_assoc,Finset.mul_sum]
  obtain ⟨i,j,s,hs,eq,le⟩ := RingContactWitness.below v d q nv norm
  have dk : d k = 0 := by unfold d; ring
  rw [scale,sub,zd,dk,mul_zero,sub_zero,mul_zero] at eq
  rw [scale] at le
  have lo := lt_of_le_of_lt le (mul_neg_of_pos_of_neg (inv_pos.mpr pos) neg)
  obtain ⟨t,ht,e⟩ := interpolate lo.le qpos.le
  have tpos : 0 < t := ht.1.lt_of_ne fun z => by
    rw [← z] at e
    exact lo.ne (by simpa [seg] using e)
  let a := (1-t)*(1-s)
  let b := (1-t)*s
  have zero : a*f i+b*f j+t*f k = 0 := by
    apply mul_left_cancel₀ nz
    unfold seg q at e
    unfold a b
    linarith only [e]
  refine ⟨i,j,a,b,t,mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hs.2),
    mul_nonneg (sub_nonneg.mpr ht.2) hs.1,tpos,by unfold a b; ring,zero,?_⟩
  apply mul_left_cancel₀ nz
  unfold seg d at eq
  unfold a b at zero ⊢
  linarith only [congrArg (fun x => (1-t)*x) eq,congrArg (fun x => h k*x) zero]

private theorem triangle_centered {n : ℕ} (f h w : Fin n → ℝ) (nn : ∀ i, 0 ≤ w i)
    (zf : ∑ i, w i*f i = 0) (zh : ∑ i, w i*h i = 0)
    (k : Fin n) (p : 0 < w k) :
    ∃ i j a b c, 0 ≤ a ∧ 0 ≤ b ∧ 0 < c ∧ a+b+c = 1 ∧
      a*f i+b*f j+c*f k = 0 ∧ a*h i+b*h j+c*h k = 0 := by
  by_cases a : f k = 0
  · by_cases b : h k = 0
    · exact ⟨k,k,0,0,1,le_rfl,le_rfl,zero_lt_one,by ring,by simp [a],by simp [b]⟩
    obtain ⟨i,j,r,s,t,u,v,z,y,e,d⟩ := pivot h f w nn zh zf k p b
    exact ⟨i,j,r,s,t,u,v,z,y,d,e⟩
  exact pivot f h w nn zf zh k p a

/-- At most three labels exhibit both means, retaining positive mass on z. -/
def Anchored (F H : X → ℝ) (P : X → Prop) (u v : ℝ) (z : X) : Prop :=
  P z ∧ ∃ x y, P x ∧ P y ∧ ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 < c ∧ a+b+c = 1 ∧
    a*F x+b*F y+c*F z = u ∧ a*H x+b*H y+c*H z = v

/-- The test works for every specified label and arbitrary subsets of states.
A zero-weight entry in the input need not satisfy P. -/
theorem anchored_iff {P : X → Prop} {u v : ℝ} {z : X} :
    (∃ ν : Law X, Supported ν P ∧ Positive ν z ∧ ν.mean F = u ∧ ν.mean H = v) ↔
      Anchored F H P u v z := by
  constructor
  · rintro ⟨ν,supp,⟨k,p,rfl⟩,rfl,rfl⟩
    have pk : P (ν.site k) := supp _ ⟨k,p,rfl⟩
    let x := fun i => if 0 < ν.weight i then ν.site i else ν.site k
    have ok (i) : P (x i) := by
      unfold x
      split
      next h => exact supp _ ⟨i,h,rfl⟩
      · exact pk
    let centered := fun (g : X → ℝ) i => g (x i) - ν.mean g
    have zero (g : X → ℝ) : ∑ i, ν.weight i * centered g i = 0 := by
      have term (i) : ν.weight i * g (x i) = ν.weight i * g (ν.site i) := by
        rcases (ν.nonneg i).eq_or_lt with h|h
        · rw [← h,zero_mul,zero_mul]
        · simp [x,h]
      simp only [centered,mul_sub,Finset.sum_sub_distrib,term,← Finset.sum_mul,ν.total,one_mul]
      exact sub_self _
    obtain ⟨i,j,a,b,c,ha,hb,hc,total,hf,hh⟩ :=
      triangle_centered _ _ _ ν.nonneg (zero F) (zero H) k p
    have restore (g : X → ℝ)
        (h : a*centered g i+b*centered g j+c*centered g k = 0) :
        a*g (x i) + b*g (x j) + c*g (ν.site k) = ν.mean g := by
      unfold centered at h
      rw [show x k = ν.site k from if_pos p] at h
      linarith only [h,congrArg (fun y => y * ν.mean g) total]
    exact ⟨pk,x i,x j,ok i,ok j,a,b,c,ha,hb,hc,total,restore F hf,restore H hh⟩
  · rintro ⟨pz,x,y,px,py,a,b,c,ha,hb,hc,total,hf,hh⟩
    let site : Fin 3 → X := fun i => if i = 0 then x else if i = 1 then y else z
    let weight : Fin 3 → ℝ := fun i => if i = 0 then a else if i = 1 then b else c
    have nn (i) : 0 ≤ weight i := by
      unfold weight
      split
      · exact ha
      split
      · exact hb
      · exact hc.le
    let ν : Law X := ⟨3,site,weight,nn,by rw [Fin.sum_univ_three]; exact total⟩
    refine ⟨ν,?_,⟨2,hc,rfl⟩,?_,?_⟩
    · rintro _ ⟨i,_,rfl⟩
      change P (site i)
      unfold site
      split
      · exact px
      split
      · exact py
      · exact pz
    · change ∑ i, weight i * F (site i) = u
      rw [Fin.sum_univ_three]
      exact hf
    · change ∑ i, weight i * H (site i) = v
      rw [Fin.sum_univ_three]
      exact hh

/-- No law quantifier remains. Repetition or zero coefficients include
one- and two-point obstructions in the same test. -/
theorem vertex_three_iff :
    Vertex F H a ↔ ¬ ∃ z, Anchored F H (fun x => x ≠ a) (F a) (H a) z := by
  unfold Vertex
  apply not_congr
  constructor
  · rintro ⟨ν,out,f,h⟩
    have ne : ∃ i, 0 < ν.weight i := by
      by_contra! bad
      have zero := Finset.sum_nonpos (s := Finset.univ) (fun i _ => bad i)
      linarith only [zero,ν.total]
    obtain ⟨i,p⟩ := ne
    exact ⟨ν.site i,anchored_iff.mp ⟨ν,out,⟨i,p,rfl⟩,f,h⟩⟩
  · rintro ⟨z,r⟩
    obtain ⟨ν,out,_,f,h⟩ := anchored_iff.mpr r
    exact ⟨ν,out,f,h⟩

assert_kernel_only anchored_iff
assert_kernel_only vertex_three_iff

end
end TetraStereo.Engine.RingContactVertex
