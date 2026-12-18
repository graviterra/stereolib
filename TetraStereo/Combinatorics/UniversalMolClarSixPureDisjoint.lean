import TetraStereo.Combinatorics.UniversalMolClarSixPureMaximum

/-! # Uniqueness of the disjoint-support pair over the complex field

Every such pair of matching vectors, after scaling and possibly
exchanging the two members, is P and Q−R.
-/
namespace TetraStereo.Clar.Patch50.Rigidity
open Finset Quantum Support Inertia
open scoped Classical ComplexConjugate
noncomputable section

def Apart (f g : State → ℂ) := ∀ s, f s = 0 ∨ g s = 0

variable {f g : State → ℂ}

theorem superpose (a : Drawn G.edge (vector f)) (b : Drawn G.edge (vector g)) (u : ℂ) :
    Drawn G.edge (vector (f + u • g)) := by
  rw [drawn_iff,inSpan_vector] at a b ⊢
  exact Submodule.add_mem _ a (Submodule.smul_mem _ _ b)

theorem rotate (d : Apart f g) (u : ℂ) (k : Complex.normSq u = 1) :
    SameZ (vector (f + g)) (vector (f + u • g)) := by
  apply labelled_z.mpr
  intro s
  rcases d s with e|e <;> simp [e,k]

theorem infinite_sum (a : Drawn G.edge (vector f)) (b : Drawn G.edge (vector g))
    (n : f ≠ 0) (m : g ≠ 0) (d : Apart f g) : (rays (f+g)).Infinite := by
  obtain ⟨s,u⟩ := Function.ne_iff.mp n
  obtain ⟨t,v⟩ := Function.ne_iff.mp m
  change f s ≠ 0 at u
  change g t ≠ 0 at v
  let φ := fun z : Frame.Phase => gram (vector (f + z.val • g))
  have inj : Function.Injective φ := by
    intro z w e
    have k := congrFun (congrFun e s) t
    simp only [φ,gram,vector,Fintype.sum_unique,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      (d s).resolve_left u,(d t).resolve_right v,mul_zero,add_zero,zero_add] at k
    exact Subtype.ext (mul_right_cancel₀ v (mul_left_cancel₀ (by simp [u]) k))
  letI := Frame.phase_infinite
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨z,rfl⟩
  exact ⟨_,(superpose a b z.val).singlet,rotate d _ z.property,rfl⟩

theorem signs {x y u v : ℂ} (d : Apart f g) (e : f + g = state x y) (t : f - g = state u v) :
    (u = x ∨ u = -x) ∧ (v = y ∨ v = -y) := by
  obtain ⟨⟨i,p⟩,j,q⟩ := supports
  have k (s : State) : state u v s = state x y s ∨ state u v s = -(state x y s) := by
    rw [←t,←e]
    rcases d s with a|a <;> simp [a]
  have a := k i
  have b := k j
  simp only [state_apply,(disjoint i).resolve_left p,mul_zero,add_zero,
    ←neg_mul,mul_left_inj' p] at a
  simp only [state_apply,(disjoint j).resolve_right q,mul_zero,zero_add,
    ←neg_mul,mul_left_inj' q] at b
  exact ⟨a,b⟩

theorem apart_iff (a : Drawn G.edge (vector f)) (b : Drawn G.edge (vector g))
    (n : f ≠ 0) (m : g ≠ 0) :
    Apart f g ↔ ∃ x y : ℂ, x ≠ 0 ∧ y ≠ 0 ∧
      ((f = x • root ∧ g = y • branch) ∨ (g = x • root ∧ f = y • branch)) := by
  constructor
  · intro d
    have h : Drawn G.edge (vector (f+g)) := by simpa using superpose a b 1
    obtain ⟨x,y,p,q,e⟩ := (infinite_iff h).mp (infinite_sum a b n m d)
    have k : SameZ (vector (state x y)) (vector (f-g)) := by
      rw [←e]
      simpa [sub_eq_add_neg] using rotate d (-1) (by simp)
    have l : Drawn G.edge (vector (f-g)) := by simpa [sub_eq_add_neg] using superpose a b (-1)
    obtain ⟨u,v,t,_,_⟩ := pure_fiber.mp ⟨l.singlet,k⟩
    refine ⟨x,y,p,q,?_⟩
    have eq (r : State) : f r + g r = x * root r + y * branch r :=
      (congrFun e r).trans (state_apply _ _ _)
    have sub (r : State) : f r - g r = u * root r + v * branch r :=
      (congrFun t r).trans (state_apply _ _ _)
    rcases signs d e t with ⟨rfl|rfl,rfl|rfl⟩
    · exact (m (funext fun i => by change g i = 0;linear_combination (eq i - sub i) / 2)).elim
    · left
      constructor <;> funext i <;> rw [Pi.smul_apply,smul_eq_mul]
      · linear_combination (eq i + sub i) / 2
      linear_combination (eq i - sub i) / 2
    · right
      constructor <;> funext i <;> rw [Pi.smul_apply,smul_eq_mul]
      · linear_combination (eq i - sub i) / 2
      linear_combination (eq i + sub i) / 2
    exact (n (funext fun i => by change f i = 0;linear_combination (eq i + sub i) / 2)).elim
  rintro ⟨x,y,_,_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ s <;> rcases disjoint s with e|e <;> simp [e]

assert_kernel_only infinite_sum
assert_kernel_only apart_iff
end
end TetraStereo.Clar.Patch50.Rigidity
