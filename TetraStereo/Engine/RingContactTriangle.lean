import TetraStereo.Engine.RingContactLine
import TetraStereo.Engine.RingContactSingle

/-!
# Three occupied conformers

A nonzero area gives explicit barycentric readings. Even one additional
allowed label can replace a small signed combination of the three occupied
states. The additional point can lie anywhere in the plane.
-/
set_option autoImplicit false
namespace TetraStereo.Engine.RingContactTriangle
open RingContactAffine RingContactLaw RingContactLine RingContactSingle
noncomputable section
variable {X : Type*} {F H : X → ℝ} {μ : Law X} {a b c : X}

def Covers (a b c : X) := ∀ x : X, x=a ∨ x=b ∨ x=c
def Triangle (F H : X → ℝ) (a b c : X) := det F H a b c ≠ 0 ∧ Covers a b c

theorem coordinates (nonzero : det F H a b c ≠ 0) (x : X) :
    ∃ s t : ℝ, F x = (1-s-t)*F a+s*F b+t*F c ∧
      H x = (1-s-t)*H a+s*H b+t*H c := by
  refine ⟨det F H a x c / det F H a b c,det F H a b x / det F H a b c,?_⟩
  constructor <;> field_simp <;> unfold det <;> ring

theorem triangle_needed (h : Determines F H μ) (ha : Positive μ a) (hb : Positive μ b)
    (hc : Positive μ c) (ab : a ≠ b) (ca : c ≠ a) (cb : c ≠ b) : Triangle F H a b c := by
  classical
  have nz : det F H a b c ≠ 0 := by
    rcases necessary h ha hb ab with pos|neg
    · exact (pos c ca cb).ne'
    · exact (neg c ca cb).ne
  refine ⟨nz,?_⟩
  intro x
  by_contra! bad
  obtain ⟨s,t,f,k⟩ := coordinates nz x
  have eq := replace_three h ha hb hc (pureLaw x) s t ((mean_pure x F).trans f)
    ((mean_pure x H).trans k) (fun z => if x=z then 1 else 0)
  simp [mean_pure,bad.1,bad.2.1,bad.2.2] at eq

/-- Area ratios decode every probe and hence each individual weight. -/
theorem decode (nz : det F H a b c ≠ 0) (μ : Law X)
    (supp : Supported μ (fun x => x=a ∨ x=b ∨ x=c)) (g : X → ℝ) :
    μ.mean g = g a + (g b-g a)*(-μ.mean (det F H a c))/det F H a b c +
      (g c-g a)*μ.mean (det F H a b)/det F H a b c := by
  have pt (x) (p : Positive μ x) : det F H a b c * g x =
      det F H a b c * g a + (g b-g a)*(-det F H a c x) + (g c-g a)*det F H a b x := by
    rcases supp x p with e|e|e <;> rw [e] <;> unfold det <;> ring
  have avg := on_support (μ := μ) (f := fun x => det F H a b c * g x)
    (g := fun x => det F H a b c * g a + (g b-g a)*(-det F H a c x) +
      (g c-g a)*det F H a b x) pt
  have scale (k : ℝ) (z : Fin μ.size → ℝ) :
      ∑ i, μ.weight i * (k*z i) = k * ∑ i, μ.weight i * z i := by
    simp only [mul_left_comm (μ.weight _) k,← Finset.mul_sum]
  have lin (f h : X → ℝ) (u v w : ℝ) :
      μ.mean (fun x => u+v*(-f x)+w*h x) = u+v*(-μ.mean f)+w*μ.mean h := by
    unfold Law.mean
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,μ.total,one_mul]
    rw [scale v (fun i => -f (μ.site i)),scale w (fun i => h (μ.site i))]
    simp only [mul_neg,Finset.sum_neg_distrib]
  rw [lin (det F H a c) (det F H a b)] at avg
  have eq : det F H a b c * μ.mean g = _ :=
    (scale (det F H a b c) (fun i => g (μ.site i))).symm.trans avg
  field_simp
  linarith only [eq]

theorem all_laws (tri : Triangle F H a b c) (μ : Law X) : Determines F H μ := by
  intro ν f h g
  rw [decode tri.1 ν (fun x _ => tri.2 x) g,decode tri.1 μ (fun x _ => tri.2 x) g,
    mean_det,mean_det,mean_det,mean_det,f,h]

theorem triangle_iff (ha : Positive μ a) (hb : Positive μ b) (hc : Positive μ c)
    (ab : a ≠ b) (ca : c ≠ a) (cb : c ≠ b) :
    Determines F H μ ↔ Triangle F H a b c :=
  ⟨fun h => triangle_needed h ha hb hc ab ca cb, fun tri => all_laws tri μ⟩

assert_kernel_only coordinates
assert_kernel_only triangle_needed
assert_kernel_only decode
assert_kernel_only all_laws
assert_kernel_only triangle_iff
end
end TetraStereo.Engine.RingContactTriangle
