import TetraStereo.Engine.RingContactLaw

/-!
# A distribution on two conformers

Both readings identify a positive two-conformer mixture exactly if its
endpoints are distinct in the plane and every other labelled structure
lies strictly on one common side of the line through them.
-/
set_option autoImplicit false
namespace TetraStereo.Engine.RingContactLine
open RingContactLaw RingContactAffine RingContactRange
noncomputable section
variable {X : Type*} {F H : X → ℝ} {μ : Law X} {a b : X}

def Separated (F H : X → ℝ) (a b : X) := F a ≠ F b ∨ H a ≠ H b

theorem separate (h : Determines F H μ) (ha : Positive μ a) (ab : a ≠ b) :
    Separated F H a b := by
  classical
  by_contra bad
  simp only [Separated,not_or,not_not] at bad
  have eq := replace_pair h ha ha (pureLaw b) 0
    (by simp [mean_pure,bad.1]) (by simp [mean_pure,bad.2])
    (fun x => if a=x then 1 else 0)
  simp [mean_pure,ab] at eq

theorem coordinate {u v : ℝ} (sep : Separated F H a b)
    (zero : (F b-F a)*(v-H a) - (H b-H a)*(u-F a) = 0) :
    ∃ s : ℝ, u = (1-s)*F a+s*F b ∧ v = (1-s)*H a+s*H b := by
  rcases sep with e|e
  · let s := (u-F a)/(F b-F a)
    have eq : s * (F b-F a) = u-F a := div_mul_cancel₀ _ (sub_ne_zero.mpr e.symm)
    refine ⟨s,by linarith only [eq],?_⟩
    apply mul_left_cancel₀ (sub_ne_zero.mpr e.symm)
    linarith only [zero,congrArg (fun y => (H b-H a)*y) eq]
  · let s := (v-H a)/(H b-H a)
    have eq : s * (H b-H a) = v-H a := div_mul_cancel₀ _ (sub_ne_zero.mpr e.symm)
    refine ⟨s,?_,by linarith only [eq]⟩
    apply mul_left_cancel₀ (sub_ne_zero.mpr e.symm)
    linarith only [zero,congrArg (fun y => (F b-F a)*y) eq]

/-- A point on the line or two points on opposite sides permit a substitution.
No generic-position hypothesis and no monotonicity of either channel. -/
theorem necessary (h : Determines F H μ) (ha : Positive μ a) (hb : Positive μ b)
    (ab : a ≠ b) : OneSide F H a b := by
  classical
  by_contra bad
  unfold OneSide at bad
  push Not at bad
  obtain ⟨⟨x,xa,xb,hx⟩,y,ya,yb,hy⟩ := bad
  obtain ⟨t,ht,e⟩ := interpolate hx hy
  let ν := pairLaw x y t ht.1 ht.2
  have line : (F b-F a)*(ν.mean H-H a) - (H b-H a)*(ν.mean F-F a) = 0 := by
    unfold ν
    rw [mean_pair,mean_pair]
    unfold seg det at e
    linarith only [e]
  obtain ⟨s,f,k⟩ := coordinate (separate h ha ab) line
  have eq := replace_pair h ha hb ν s f k (fun z => if z=a ∨ z=b then 0 else 1)
  simp [ν,mean_pair,xa,xb,ya,yb] at eq

theorem mean_det (μ : Law X) (F H : X → ℝ) (a b : X) :
    μ.mean (det F H a b) =
      (F b-F a)*(μ.mean H-H a) - (H b-H a)*(μ.mean F-F a) := by
  have aux (k : ℝ) (g : X → ℝ) :
      (∑ i, μ.weight i * (k*(g (μ.site i)-g a))) = k*(μ.mean g-g a) := by
    simp only [mul_left_comm (μ.weight _) k,← Finset.mul_sum,mul_sub,
      Finset.sum_sub_distrib,← Finset.sum_mul,μ.total,one_mul,Law.mean]
  unfold Law.mean det
  simp only [mul_sub (μ.weight _) ((F b-F a)*_) ((H b-H a)*_),Finset.sum_sub_distrib]
  rw [aux _ H,aux _ F]
  rfl

theorem on_support {f g : X → ℝ} (h : ∀ x, Positive μ x → f x = g x) :
    μ.mean f = μ.mean g := by
  apply Finset.sum_congr rfl
  intro i _
  rcases (μ.nonneg i).eq_or_lt with z|p
  · simp [← z]
  rw [h _ ⟨i,p,rfl⟩]

theorem vanish {f : X → ℝ} (nn : ∀ x, 0 ≤ f x) (z : μ.mean f = 0) :
    ∀ x, Positive μ x → f x = 0 := by
  rintro _ ⟨i,p,rfl⟩
  have le : μ.weight i*f (μ.site i) ≤ μ.mean f :=
    Finset.single_le_sum (f := fun j => μ.weight j*f (μ.site j))
      (fun j _ => mul_nonneg (μ.nonneg j) (nn _)) (Finset.mem_univ i)
  exact (mul_eq_zero.mp (le_antisymm (le.trans z.le) (mul_nonneg p.le (nn _)))).resolve_left p.ne'

theorem same_on_pair {ν : Law X} (ha : Supported μ (fun x => x=a ∨ x=b))
    (hb : Supported ν (fun x => x=a ∨ x=b)) (ne : F a ≠ F b) (e : ν.mean F = μ.mean F)
    (g : X → ℝ) : ν.mean g = μ.mean g := by
  let k := (g b - g a) / (F b - F a)
  have slope : k * (F b - F a) = g b - g a := div_mul_cancel₀ _ (sub_ne_zero.mpr ne.symm)
  have avg (ρ : Law X) (hρ : Supported ρ (fun x => x=a ∨ x=b)) :
      ρ.mean g = k * ρ.mean F + (g a - k*F a) := by
    rw [← mean_affine (L := F) (a := k) (b := g a - k*F a)
      (S := fun x => k * F x + (g a - k*F a)) (fun _ => rfl) ρ]
    apply on_support
    intro x hx
    rcases hρ x hx with u|u <;> rw [u] <;> linarith only [slope]
  rw [avg ν hb,avg μ ha,e]

theorem along {ν : Law X} (supp : Supported μ (fun x => x=a ∨ x=b))
    (sep : Separated F H a b) (pos : ∀ x, x ≠ a → x ≠ b → 0 < det F H a b x)
    (f : ν.mean F = μ.mean F) (h : ν.mean H = μ.mean H) (g : X → ℝ) :
    ν.mean g = μ.mean g := by
  have zero : μ.mean (det F H a b) = 0 := by
    calc
      _ = μ.mean (fun _ => 0) := by
        apply on_support
        intro x hx
        rcases supp x hx with e|e <;> rw [e] <;> unfold det <;> ring
      _ = 0 := by simp [Law.mean]
  have z : ν.mean (det F H a b) = 0 := by
    rw [mean_det] at zero ⊢
    rw [f,h,zero]
  have nn (x) : 0 ≤ det F H a b x := by
    by_cases u : x=a
    · simp [u,det]
    by_cases v : x=b
    · simp [v,det,mul_comm]
    exact (pos x u v).le
  have target : Supported ν (fun x => x=a ∨ x=b) := by
    intro x hx
    by_contra! no
    exact (pos x no.1 no.2).ne' (vanish nn z x hx)
  rcases sep with ne|ne
  · exact same_on_pair supp target ne f g
  · exact same_on_pair supp target ne h g

theorem sufficient (supp : Supported μ (fun x => x=a ∨ x=b))
    (sep : Separated F H a b) (side : OneSide F H a b) : Determines F H μ := by
  intro ν f h g
  rcases side with p|n
  · exact along supp sep p f h g
  · have p (x) (u : x ≠ a) (v : x ≠ b) : 0 < det H F a b x :=
      sub_pos.mpr (sub_neg.mp (n x u v))
    exact along supp (Or.symm sep) p h f g

theorem pair_iff (ha : Positive μ a) (hb : Positive μ b) (ab : a ≠ b)
    (supp : Supported μ (fun x => x=a ∨ x=b)) :
    Determines F H μ ↔ Separated F H a b ∧ OneSide F H a b :=
  ⟨fun h => ⟨separate h ha ab,necessary h ha hb ab⟩,fun p => sufficient supp p.1 p.2⟩

assert_kernel_only separate
assert_kernel_only coordinate
assert_kernel_only necessary
assert_kernel_only mean_det
assert_kernel_only on_support
assert_kernel_only vanish
assert_kernel_only same_on_pair
assert_kernel_only along
assert_kernel_only sufficient
assert_kernel_only pair_iff
end
end TetraStereo.Engine.RingContactLine
