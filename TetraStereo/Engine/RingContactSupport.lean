import TetraStereo.KernelOnly
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Three states suffice for a binary population and one contact

The available structures can form an arbitrary space. Only the finite support
of the proposed ensemble is inspected. Within each class take its least and
greatest signal in that support. Starting with both minima, increase the
first contribution up to its maximum, then increase the second. At most one
class needs an interior mixture. This is the planar Carathéodory bound with
an explicit construction that needs no global extrema.
-/

set_option autoImplicit false
namespace TetraStereo.Engine.RingContactSupport
noncomputable section

def hit (b : Bool) : ℝ := if b then 1 else 0

/-- Split mass between two endpoints. This also covers a zero mass and
coincident endpoints, without dividing by zero. -/
theorem interpolate (m a b y : ℝ) (hm : 0 ≤ m) (lo : m*a ≤ y) (hi : y ≤ m*b) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u + v = m ∧ u*a + v*b = y := by
  by_cases h : a < b
  · let t := (y-m*a)/(b-a)
    have t0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr h.le)
    have tm : t ≤ m := (div_le_iff₀ (sub_pos.mpr h)).mpr (by linarith only [hi])
    have eq : t*(b-a) = y-m*a := div_mul_cancel₀ _ (sub_pos.mpr h).ne'
    exact ⟨m-t,t,sub_nonneg.mpr tm,t0,by linarith only,by linarith only [eq]⟩
  · have hba := mul_le_mul_of_nonneg_left (le_of_not_gt h) hm
    exact ⟨m,0,hm,le_rfl,add_zero _,by linarith only [hba,lo,hi]⟩

section
variable {I : Type*} [Fintype I]

def mass (w : I → ℝ) := ∑ i, w i
def mean (w s : I → ℝ) := ∑ i, w i * s i

private def part (w : I → ℝ) (q : I → Bool) (b : Bool) (i : I) :=
  if q i = b then w i else 0

omit [Fintype I] in
private theorem part_nonneg (w : I → ℝ) (q : I → Bool) (b : Bool) (hw : ∀ i, 0 ≤ w i)
    (i : I) : 0 ≤ part w q b i := by
  unfold part
  split
  · exact hw i
  · exact le_rfl

private theorem ends (w s : I → ℝ) (q : I → Bool) (b : Bool)
    (hw : ∀ i, 0 ≤ w i) (h1 : mass w = 1) :
    ∃ i j, 0 < w i ∧ 0 < w j ∧ q i = q j ∧
      mass (part w q b) * hit (q i) = mean (part w q b) (fun k => hit (q k)) ∧
      mass (part w q b) * s i ≤ mean (part w q b) s ∧
      mean (part w q b) s ≤ mass (part w q b) * s j := by
  let v := part w q b
  have hv : ∀ i, 0 ≤ v i := part_nonneg w q b hw
  let t := Finset.univ.filter (fun i => 0 < v i)
  have mem (i : I) (h : 0 < v i) : i ∈ t :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩
  have prop (i : I) (h : i ∈ t) : 0 < w i ∧ q i = b := by
    have pos : 0 < v i := (Finset.mem_filter.mp h).2
    by_cases e : q i = b
    · exact ⟨by simpa [v,part,e] using pos,e⟩
    · simp [v,part,e] at pos
  by_cases ht : t.Nonempty
  · obtain ⟨i,hi,low⟩ := t.exists_min_image s ht
    obtain ⟨j,hj,high⟩ := t.exists_max_image s ht
    obtain ⟨wi,ei⟩ := prop i hi
    obtain ⟨wj,ej⟩ := prop j hj
    refine ⟨i,j,wi,wj,ei.trans ej.symm,?_,?_,?_⟩
    · unfold mass mean
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      rcases (hv k).eq_or_lt with h|h
      · rw [show part w q b k = 0 from h.symm, zero_mul, zero_mul]
      · simp only [ei, (prop k (mem k h)).2]
    · unfold mass mean
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro k _
      rcases (hv k).eq_or_lt with h|h
      · rw [show part w q b k = 0 from h.symm, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (low k (mem k h)) h.le
    · unfold mass mean
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro k _
      rcases (hv k).eq_or_lt with h|h
      · rw [show part w q b k = 0 from h.symm, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (high k (mem k h)) h.le
  · have z (i : I) : part w q b i = 0 :=
      le_antisymm (le_of_not_gt fun h => ht ⟨i,mem i h⟩) (hv i)
    have pos : 0 < mass w := by rw [h1]; exact zero_lt_one
    obtain ⟨i,_,wi⟩ :=
      (Finset.sum_pos_iff_of_nonneg (fun j (_ : j ∈ Finset.univ) => hw j)).mp pos
    exact ⟨i,i,wi,wi,rfl,by simp [mass,mean,z],by simp [mass,mean,z],by simp [mass,mean,z]⟩

/-- All three indices are drawn from the positive support. The first two
share a label. Indices may coincide and new weights may be zero. -/
theorem compress (w s : I → ℝ) (q : I → Bool)
    (hw : ∀ i, 0 ≤ w i) (h1 : mass w = 1) :
    ∃ i j k : I, 0 < w i ∧ 0 < w j ∧ 0 < w k ∧ q i = q j ∧
      ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a+b+c = 1 ∧
        a*hit (q i) + b*hit (q j) + c*hit (q k) = mean w (fun t => hit (q t)) ∧
        a*s i + b*s j + c*s k = mean w s := by
  let u := part w q false
  let v := part w q true
  have hu : 0 ≤ mass u := Finset.sum_nonneg fun i _ => part_nonneg w q false hw i
  have hv : 0 ≤ mass v := Finset.sum_nonneg fun i _ => part_nonneg w q true hw i
  have partition (i : I) : u i + v i = w i := by cases e : q i <;> simp [u,v,part,e]
  have ms : mass u + mass v = 1 := by
    rw [← h1]
    unfold mass
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => partition i)
  have splitMean (f : I → ℝ) : mean u f + mean v f = mean w f := by
    unfold mean
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← add_mul, partition]
  obtain ⟨i,j,wi,wj,ij,eu,li,uj⟩ := ends w s q false hw h1
  obtain ⟨k,l,wk,wl,kl,ev,lk,ul⟩ := ends w s q true hw h1
  have total : mass u * hit (q i) + mass v * hit (q k) =
      mean w (fun t => hit (q t)) :=
    (congrArg₂ (· + ·) eu ev).trans (splitMean _)
  have low := (add_le_add li lk).trans_eq (splitMean s)
  have high := (splitMean s).symm.trans_le (add_le_add uj ul)
  rcases le_total (mean w s) (mass u*s j + mass v*s k) with left|right
  · obtain ⟨a,b,ha,hb,sum,eq⟩ := interpolate (mass u) (s i) (s j)
      (mean w s - mass v*s k) hu (by linarith only [low]) (by linarith only [left])
    refine ⟨i,j,k,wi,wj,wk,ij,a,b,mass v,ha,hb,hv,by rw [sum,ms],?_,?_⟩
    · rw [← ij,← add_mul,sum,total]
    · linarith only [eq]
  · obtain ⟨a,b,ha,hb,sum,eq⟩ := interpolate (mass v) (s k) (s l)
      (mean w s - mass u*s j) hv (by linarith only [right]) (by linarith only [high])
    refine ⟨k,l,j,wk,wl,wj,kl,a,b,mass u,ha,hb,hu,by rw [sum,add_comm,ms],?_,?_⟩
    · rw [← kl,← ij,← add_mul,sum,add_comm,total]
    · linarith only [eq]

end

variable {X : Type*}

/-- Population and mean measured on the same finite probability law. -/
def attainable (q : X → Bool) (s : X → ℝ) (p y : ℝ) : Prop :=
  ∃ (n : ℕ) (x : Fin n → X) (w : Fin n → ℝ), (∀ i, 0 ≤ w i) ∧ mass w = 1 ∧
    mean w (fun i => hit (q (x i))) = p ∧ mean w (fun i => s (x i)) = y

theorem attainable_iff (q : X → Bool) (s : X → ℝ) (p y : ℝ) :
    attainable q s p y ↔
    ∃ i j k : X, q i = q j ∧
      ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a+b+c = 1 ∧
        a*hit (q i) + b*hit (q j) + c*hit (q k) = p ∧ a*s i + b*s j + c*s k = y := by
  constructor
  · rintro ⟨n,x,w,hw,h1,rfl,rfl⟩
    obtain ⟨i,j,k,_,_,_,hij,h⟩ :=
      compress w (fun t => s (x t)) (fun t => q (x t)) hw h1
    exact ⟨x i,x j,x k,hij,h⟩
  · rintro ⟨i,j,k,_,a,b,c,ha,hb,hc,h1,hp,hy⟩
    let x : Fin 3 → X := fun t => if t = 0 then i else if t = 1 then j else k
    let w : Fin 3 → ℝ := fun t => if t = 0 then a else if t = 1 then b else c
    refine ⟨3,x,w,?_,?_,?_,?_⟩
    · intro t
      fin_cases t
      · exact ha
      · exact hb
      · exact hc
    · rw [mass, Fin.sum_univ_three]
      exact h1
    · rw [mean, Fin.sum_univ_three]
      exact hp
    · rw [mean, Fin.sum_univ_three]
      exact hy

/-- The bound is sharp, even with positive responses proportional to the
inverse sixth powers of 6, 3 and 2. This example concerns scalar data. -/
theorem three_needed :
    let q : Fin 3 → Bool := fun i => decide (i.val ≠ 0)
    let s : Fin 3 → ℝ := fun i => if i.val = 0 then 1 else if i.val = 1 then 64 else 729
    attainable q s (1/2) (795/4) ∧
      ¬ ∃ (i j : Fin 3) (a b : ℝ), a+b=1 ∧
        a*hit (q i) + b*hit (q j) = 1/2 ∧ a*s i + b*s j = 795/4 := by
  intro q s
  constructor
  · apply (attainable_iff _ _ _ _).mpr
    refine ⟨1,2,0,rfl,1/4,1/4,1/2,?_⟩
    change (0 : ℝ) ≤ 1/4 ∧ 0 ≤ (1:ℝ)/4 ∧ 0 ≤ (1:ℝ)/2 ∧ (1:ℝ)/4+1/4+1/2=1 ∧
      (1:ℝ)/4*1+1/4*1+1/2*0=1/2 ∧ (1:ℝ)/4*64+1/4*729+1/2*1=795/4
    norm_num
  · rintro ⟨i,j,a,b,h,hp,hy⟩
    fin_cases i <;> fin_cases j <;> simp [q,s,hit] at hp hy <;> norm_num at hp hy <;> linarith

assert_kernel_only interpolate
assert_kernel_only compress
assert_kernel_only attainable_iff
assert_kernel_only three_needed

end
end TetraStereo.Engine.RingContactSupport
