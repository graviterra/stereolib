import TetraStereo.Engine.RingContactAffine
import TetraStereo.Engine.RingContactRange

/-!
# Identifying a distribution from two scalar means

A conformation is a labelled state. Repetitions of the same state contribute
to a single mass. Equality of the means of every probe includes indicators.
-/
set_option autoImplicit false
namespace TetraStereo.Engine.RingContactLaw
open RingContactAffine
noncomputable section
variable {X : Type*}

def Positive (μ : Law X) (x : X) : Prop :=
  ∃ i, 0 < μ.weight i ∧ μ.site i = x

def Supported (μ : Law X) (P : X → Prop) : Prop := ∀ x, Positive μ x → P x

def Determines (F H : X → ℝ) (μ : Law X) : Prop :=
  ∀ ν : Law X, ν.mean F = μ.mean F → ν.mean H = μ.mean H →
    ∀ g : X → ℝ, ν.mean g = μ.mean g

def Single (F : X → ℝ) (μ : Law X) := Determines F F μ

def Synergy (F H : X → ℝ) (μ : Law X) : Prop :=
  ¬ Single F μ ∧ ¬ Single H μ ∧ Determines F H μ

def det (F H : X → ℝ) (a b c : X) :=
  (F b-F a)*(H c-H a) - (H b-H a)*(F c-F a)

def OneSide (F H : X → ℝ) (a b : X) : Prop :=
  (∀ x, x ≠ a → x ≠ b → 0 < det F H a b x) ∨
  (∀ x, x ≠ a → x ≠ b → det F H a b x < 0)

variable {F H : X → ℝ} {μ : Law X} {a b c : X}

/-- Subtract a small multiple of signed weights on occupied rows and
insert the same multiple of an alternative probability law. -/
theorem replace_signed (h : Determines F H μ) (ν : Law X) (v : Fin μ.size → ℝ)
    (occupied : ∀ i, 0 < v i → 0 < μ.weight i) (total : ∑ i, v i = 1)
    (f : ν.mean F = ∑ i, v i * F (μ.site i)) (k : ν.mean H = ∑ i, v i * H (μ.site i)) :
    ∀ g : X → ℝ, ν.mean g = ∑ i, v i * g (μ.site i) := by
  classical
  let A := Finset.univ.filter (fun i => 0 < v i)
  have ne : A.Nonempty := by
    by_contra bad
    have neg (i) : v i ≤ 0 := le_of_not_gt fun e =>
      bad ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩
    have z : ∑ i, v i ≤ 0 := Finset.sum_nonpos (fun i _ => neg i)
    linarith only [total,z]
  obtain ⟨j,hj,small⟩ := A.exists_min_image (fun i => μ.weight i / v i) ne
  have pos := (Finset.mem_filter.mp hj).2
  let t := μ.weight j / v j
  have ht : 0 < t := div_pos (occupied j pos) pos
  let u : Fin (μ.size+ν.size) → ℝ := Fin.addCases (fun i => μ.weight i-t*v i) (fun i => t*ν.weight i)
  have nn (i) : 0 ≤ u i := by
    refine Fin.addCases (motive := fun i => 0 ≤ u i) (fun l => ?_) (fun l => ?_) i
    · have le : t*v l ≤ μ.weight l := by
        rcases lt_or_ge 0 (v l) with p|n
        · exact (le_div_iff₀ p).mp (small l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩))
        · exact (mul_nonpos_of_nonneg_of_nonpos ht.le n).trans (μ.nonneg l)
      simpa [u] using sub_nonneg.mpr le
    · simpa [u] using mul_nonneg ht.le (ν.nonneg l)
  have norm : ∑ i, u i = 1 := by
    simp [u,Fin.sum_univ_add,Finset.sum_sub_distrib,← Finset.mul_sum,total,μ.total,ν.total]
  let ρ : Law X := ⟨_,Fin.addCases μ.site ν.site,u,nn,norm⟩
  have move (g : X → ℝ) : ρ.mean g = μ.mean g - t*(∑ i, v i*g (μ.site i)) + t*ν.mean g := by
    simp [Law.mean,ρ,u,Fin.sum_univ_add,sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum]
  intro g
  have eq := h ρ (by rw [move,f,sub_add_cancel]) (by rw [move,k,sub_add_cancel]) g
  rw [move] at eq
  apply mul_left_cancel₀ ht.ne'
  linarith only [eq]

/-- Signed barycentric coefficients need no upper or lower bounds. -/
theorem replace_three (h : Determines F H μ) (ha : Positive μ a)
    (hb : Positive μ b) (hc : Positive μ c) (ν : Law X) (s t : ℝ)
    (f : ν.mean F = (1-s-t)*F a+s*F b+t*F c) (k : ν.mean H = (1-s-t)*H a+s*H b+t*H c) :
    ∀ g : X → ℝ, ν.mean g = (1-s-t)*g a+s*g b+t*g c := by
  obtain ⟨i,hi,rfl⟩ := ha
  obtain ⟨j,hj,rfl⟩ := hb
  obtain ⟨l,hl,rfl⟩ := hc
  let v (m : Fin μ.size) := (if m=i then 1-s-t else 0) +
    (if m=j then s else 0) + (if m=l then t else 0)
  have occupied (m) (p : 0 < v m) : 0 < μ.weight m := by
    by_cases e : m = i
    · exact e.symm ▸ hi
    by_cases d : m = j
    · exact d.symm ▸ hj
    by_cases u : m = l
    · exact u.symm ▸ hl
    simp [v,e,d,u] at p
  have norm : ∑ m, v m = 1 := by
    simp [v,Finset.sum_add_distrib]
    ring
  have dot (g : X → ℝ) : ∑ m, v m*g (μ.site m) =
      (1-s-t)*g (μ.site i)+s*g (μ.site j)+t*g (μ.site l) := by
    simp [v,add_mul,ite_mul,Finset.sum_add_distrib]
  intro g
  rw [← dot]
  exact replace_signed h ν v occupied norm (f.trans (dot F).symm) (k.trans (dot H).symm) g

theorem replace_pair (h : Determines F H μ) (ha : Positive μ a) (hb : Positive μ b)
    (ν : Law X) (s : ℝ) (f : ν.mean F = (1-s)*F a+s*F b) (k : ν.mean H = (1-s)*H a+s*H b) :
    ∀ g : X → ℝ, ν.mean g = (1-s)*g a+s*g b := by
  simpa using replace_three h ha hb hb ν s 0 (by simpa using f) (by simpa using k)

assert_kernel_only replace_signed
assert_kernel_only replace_three
assert_kernel_only replace_pair
end
end TetraStereo.Engine.RingContactLaw
