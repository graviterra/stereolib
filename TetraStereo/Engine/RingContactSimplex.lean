import TetraStereo.Engine.RingContactVertex
import TetraStereo.Engine.RingContactTriangle

/-!
# The universal two-contact test

Mark a label when a triangle, edge or point explaining the measured pair
can put positive weight there. The marked labels must themselves form
one simplex. This is a test on the readings, with no proposed law as input.
For a known candidate the equivalent support test needs no unknown weights.
-/
set_option autoImplicit false
namespace TetraStereo.Engine.RingContactSimplex
open RingContactLaw RingContactAffine RingContactVertex RingContactLine
open RingContactTriangle RingContactSingle
noncomputable section
variable {X : Type*} {F H : X → ℝ} {μ ν : Law X} {a b c : X}

/-- One point, two distinct points, or three noncollinear points.
Each label counts, including coincident conformational signatures. -/
def Simple (F H : X → ℝ) (A : X → Prop) : Prop :=
  (∃ a, ∀ x, A x → x=a) ∨
  (∃ a b, Separated F H a b ∧ ∀ x, A x → x=a ∨ x=b) ∨
  (∃ a b c, det F H a b c ≠ 0 ∧ ∀ x, A x → x=a ∨ x=b ∨ x=c)

def Live (F H : X → ℝ) (u v : ℝ) := Anchored F H (fun _ => True) u v

def Test (F H : X → ℝ) (u v : ℝ) := Simple F H (Live F H u v)

/-- The three direct geometric alternatives for a candidate support. -/
def Geometry (F H : X → ℝ) (P : X → Prop) : Prop :=
  (∃ a, (∀ x, P x → x=a) ∧ Vertex F H a) ∨
  (∃ a b, (∀ x, P x → x=a ∨ x=b) ∧ Separated F H a b ∧ OneSide F H a b) ∨
  (∃ a b c, Triangle F H a b c)

theorem occupied (μ : Law X) : ∃ a, Positive μ a := by
  by_contra! bad
  have z : ∑ i, μ.weight i ≤ 0 := Finset.sum_nonpos fun i _ =>
    le_of_not_gt fun p => bad _ ⟨i,p,rfl⟩
  linarith only [z,μ.total]

theorem support_iff : Determines F H μ ↔ Geometry F H (Positive μ) := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := occupied μ
    by_cases one : Supported μ (fun x => x=a)
    · exact Or.inl ⟨a,one,(vertex_iff one).mp h⟩
    unfold Supported at one
    push Not at one
    obtain ⟨b,hb,ba⟩ := one
    by_cases two : Supported μ (fun x => x=a ∨ x=b)
    · exact Or.inr (Or.inl ⟨a,b,two,(pair_iff ha hb ba.symm two).mp h⟩)
    unfold Supported at two
    push Not at two
    obtain ⟨c,hc,ca,cb⟩ := two
    exact Or.inr (Or.inr ⟨a,b,c,triangle_needed h ha hb hc ba.symm ca cb⟩)
  · rintro (⟨a,one,ext⟩|⟨a,b,two,sep,side⟩|⟨a,b,c,tri⟩)
    · exact (vertex_iff (μ := μ) (a := a) one).mpr ext
    · exact sufficient two sep side
    · exact all_laws tri μ

theorem support_invariant (e : ∀ x, Positive μ x ↔ Positive ν x) :
    Determines F H μ ↔ Determines F H ν := by
  rw [support_iff,support_iff,show Positive μ = Positive ν from funext fun x => propext (e x)]

theorem transfer (eq : ∀ g : X → ℝ, ν.mean g = μ.mean g) (p : Positive ν a) :
    Positive μ a := by
  classical
  by_contra bad
  let g (x : X) : ℝ := if x=a then 1 else 0
  have z : μ.mean g = μ.mean (fun _ => 0) := on_support fun x h =>
    if_neg (fun e : x = a => bad (e ▸ h))
  have w : ν.mean g = 0 := by rw [eq,z]; simp [Law.mean]
  have nonneg (x : X) : 0 ≤ g x := by unfold g; split <;> simp
  have abs := vanish nonneg w a p
  simp [g] at abs

theorem live_iff {u v : ℝ} : Live F H u v a ↔
    ∃ ξ : Law X, Positive ξ a ∧ ξ.mean F = u ∧ ξ.mean H = v := by
  unfold Live
  rw [← anchored_iff]
  exact ⟨fun ⟨ξ,_,p,f,k⟩ => ⟨ξ,p,f,k⟩,fun ⟨ξ,p,f,k⟩ => ⟨ξ,fun _ _ => trivial,p,f,k⟩⟩

theorem same {A : X → Prop} (ok : Simple F H A) (m : Supported μ A) (n : Supported ν A)
    (f : ν.mean F = μ.mean F) (k : ν.mean H = μ.mean H) (g : X → ℝ) :
    ν.mean g = μ.mean g := by
  rcases ok with ⟨a,z⟩|⟨a,b,sep,z⟩|⟨a,b,c,nz,z⟩
  · have avg (ρ : Law X) (u : Supported ρ A) : ρ.mean g = g a := by
      have e : ρ.mean g = ρ.mean (fun _ => g a) :=
        on_support fun x p => congrArg g (z x (u x p))
      rw [e]
      simp [Law.mean,← Finset.sum_mul,ρ.total]
    exact (avg ν n).trans (avg μ m).symm
  · have s : Supported μ (fun x => x=a ∨ x=b) := fun x p => z x (m x p)
    have t : Supported ν (fun x => x=a ∨ x=b) := fun x p => z x (n x p)
    rcases sep with ne|ne
    · exact same_on_pair s t ne f g
    · exact same_on_pair s t ne k g
  · rw [decode nz ν (fun x p => z x (n x p)) g,decode nz μ (fun x p => z x (m x p)) g,
      mean_det,mean_det,mean_det,mean_det,f,k]

theorem reading_iff : Determines F H μ ↔ Test F H (μ.mean F) (μ.mean H) := by
  constructor
  · intro h
    have sub (x) (e : Live F H (μ.mean F) (μ.mean H) x) : Positive μ x := by
      obtain ⟨ξ,p,f,k⟩ := live_iff.mp e
      exact transfer (h ξ f k) p
    rcases support_iff.mp h with ⟨a,z,_⟩|⟨a,b,z,sep,_⟩|⟨a,b,c,nz,z⟩
    · exact Or.inl ⟨a,fun x p => z _ (sub x p)⟩
    · exact Or.inr (Or.inl ⟨a,b,sep,fun x p => z _ (sub x p)⟩)
    · exact Or.inr (Or.inr ⟨a,b,c,nz,fun x _ => z x⟩)
  · intro ok ξ f k
    exact same ok (fun _ p => live_iff.mpr ⟨μ,p,rfl,rfl⟩) (fun _ p =>
      live_iff.mpr ⟨ξ,p,f,k⟩) f k

theorem synergy_iff : Synergy F H μ ↔
    ¬ Test F F (μ.mean F) (μ.mean F) ∧ ¬ Test H H (μ.mean H) (μ.mean H) ∧
    Test F H (μ.mean F) (μ.mean H) := by
  simp only [Synergy,Single,reading_iff]

/-- A witness for three prescribed positive labels. -/
theorem triple (a b c : X) : ∃ μ : Law X, Positive μ a ∧ Positive μ b ∧ Positive μ c := by
  let μ : Law X := ⟨3,fun i => if i=0 then a else if i=1 then b else c,fun _ => 1/3,
    fun _ => by norm_num,by rw [Fin.sum_univ_three]; norm_num⟩
  have h : (0:ℝ) < 1/3 := by norm_num
  exact ⟨μ,⟨(0 : Fin 3),h,rfl⟩,⟨(1 : Fin 3),h,rfl⟩,⟨(2 : Fin 3),h,rfl⟩⟩

theorem on_two (cover : ∀ x : X, x=a ∨ x=b) (d : F a ≠ F b) (μ : Law X) :
    Single F μ :=
  fun _ f _ => same_on_pair (fun x _ => cover x) (fun x _ => cover x) d f

/-- Both scalar maps individually fail somewhere and the paired map works
everywhere exactly for an entire library of three noncollinear labels. -/
theorem global_iff :
    ((∃ μ : Law X, ¬ Single F μ) ∧ (∃ μ : Law X, ¬ Single H μ) ∧
      ∀ μ : Law X, Determines F H μ) ↔ ∃ a b c : X, Triangle F H a b c := by
  constructor
  · rintro ⟨⟨μ,m⟩,⟨ν,n⟩,all⟩
    obtain ⟨a,ha⟩ := occupied μ
    have other : ∃ b, b ≠ a := by
      by_contra! bad
      exact m (fun ξ f _ => same (F := F) (H := F) (A := fun _ => True)
        (Or.inl ⟨a,fun x _ => bad x⟩) (fun _ _ => trivial) (fun _ _ => trivial)
        f f)
    obtain ⟨b,ba⟩ := other
    by_cases two : ∀ x : X, x=a ∨ x=b
    · rcases separate (all μ) ha ba.symm with d|d
      · exact (m (on_two two d μ)).elim
      · exact (n (on_two two d ν)).elim
    push Not at two
    obtain ⟨c,ca,cb⟩ := two
    obtain ⟨ρ,i,j,k⟩ := triple a b c
    exact ⟨a,b,c,triangle_needed (all ρ) i j k ba.symm ca cb⟩
  · rintro ⟨a,b,c,tri⟩
    have nz := tri.1
    have ab : a ≠ b := by rintro rfl; simp [det] at nz
    have ca : c ≠ a := by rintro rfl; simp [det] at nz
    have cb : c ≠ b := by rintro rfl; simp [det,mul_comm] at nz
    obtain ⟨μ,i,j,_⟩ := triple a b c
    exact ⟨⟨μ,ambiguous i j ab ca cb⟩,⟨μ,ambiguous i j ab ca cb⟩,all_laws tri⟩

/-- Reading-only formulation. The existence condition rejects observations
outside the hull, even if the empty set passes the independence test. -/
def UniqueAt (F H : X → ℝ) (u v : ℝ) : Prop :=
  ∃ μ : Law X, μ.mean F = u ∧ μ.mean H = v ∧
    ∀ ν : Law X, ν.mean F = u → ν.mean H = v → ∀ g : X → ℝ, ν.mean g = μ.mean g

theorem unique_at_iff (F H : X → ℝ) (u v : ℝ) :
    UniqueAt F H u v ↔ (∃ x, Live F H u v x) ∧ Test F H u v := by
  constructor
  · rintro ⟨μ,rfl,rfl,h⟩
    obtain ⟨x,p⟩ := occupied μ
    exact ⟨⟨x,live_iff.mpr ⟨μ,p,rfl,rfl⟩⟩,reading_iff.mp h⟩
  · rintro ⟨⟨x,h⟩,ok⟩
    obtain ⟨μ,_,rfl,rfl⟩ := live_iff.mp h
    exact ⟨μ,rfl,rfl,reading_iff.mpr ok⟩

assert_kernel_only occupied
assert_kernel_only support_iff
assert_kernel_only support_invariant
assert_kernel_only transfer
assert_kernel_only live_iff
assert_kernel_only same
assert_kernel_only reading_iff
assert_kernel_only synergy_iff
assert_kernel_only triple
assert_kernel_only on_two
assert_kernel_only global_iff
assert_kernel_only unique_at_iff
end
end TetraStereo.Engine.RingContactSimplex
