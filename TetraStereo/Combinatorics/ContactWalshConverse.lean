import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import TetraStereo.Combinatorics.ContactWalsh
import TetraStereo.Combinatorics.ContactSpan

/-! # Realizing exactly the readings of all Freiman phases

Each frequency has a duplicated sign. Each pair-sum coincidence has
one additional duplicated sign enforcing that coincidence on the signs.
The resulting selectors use exactly the prescribed Walsh spectrum.
Packing their linear relations into one integer equation on sign vectors
preserves every phase reading and admits no others.
-/

namespace TetraStereo.Combinatorics.ContactWalshConverse

open Finset ContactWalsh ContactSpan
open scoped Classical
noncomputable section

private def cube {K : Type*} (d : K → Bool) (i : K) : ℤ := if d i then 1 else -1

/-- One integer equation cuts out the same sign vertices as any real subspace. -/
theorem one_equation {K : Type*} [Fintype K] (W : Submodule ℝ (K → ℝ)) :
    ∃ c : K → ℤ, ∀ y : K → ℝ, (∀ i, Sign (y i)) →
      ((∑ i, (c i : ℝ) * y i) = 0 ↔ y ∈ W) := by
  let Bad := {d : K → Bool // realLift cube d ∉ W}
  have sub : Submodule.span ℝ (W : Set (K → ℝ)) ≤ W :=
    Submodule.span_le.mpr (fun _ h => h)
  obtain ⟨probe,hz,avoid⟩ := (separate ℝ (W : Set (K → ℝ))
    (fun d : Bad => realLift cube d.val)).mpr (fun d h => d.property (sub h))
  obtain ⟨c,hc⟩ := integerize (cube (K := K)) probe
  refine ⟨c,fun y sy => ?_⟩
  let d := fun i => decide (y i = 1)
  have repr : realLift cube d = y := by
    funext i
    rcases sy i with h | h <;> norm_num [realLift,cube,d,h]
  have eq : (∑ i, (c i : ℝ) * y i) = ((∑ i, cube d i * c i : ℤ) : ℝ) := by
    rw [Int.cast_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_comm,Int.cast_mul,← congrFun repr i]
    rfl
  rw [eq,Int.cast_eq_zero,hc,← repr]
  exact ⟨fun h => by_contra fun bad => avoid ⟨d,bad⟩ h,fun h => hz _ h⟩

theorem gadget {x y z w : ℝ} (sx : Sign x) (sy : Sign y) (sz : Sign z) (sw : Sign w) :
    Sign ((2 : ℝ)⁻¹ * (x + y + z - w)) ↔ x * y = z * w := by
  rcases sx with rfl | rfl <;> rcases sy with rfl | rfl <;>
    rcases sz with rfl | rfl <;> rcases sw with rfl | rfl <;> norm_num [Sign]

private theorem phase_mul (x y : ZMod 2) : phase (x+y) = phase x * phase y := by
  have bit : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have two : (1 : ZMod 2) + 1 = 0 := by decide
  rcases bit x with rfl | rfl <;> rcases bit y with rfl | rfl <;> simp [phase,two]

private theorem phase_inj : Function.Injective phase := by
  intro x y
  have bit : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases bit x with rfl | rfl <;> rcases bit y with rfl | rfl <;> norm_num [phase]

private theorem signed (x : ZMod 2) : Sign (phase x) := by
  unfold phase
  split <;> simp [Sign]

variable {I J : Type*} [Fintype I]

abbrev Relation (B : Finset (Cube I)) :=
  {r : B × B × B × B // r.1.val + r.2.1.val = r.2.2.1.val + r.2.2.2.val}

abbrev Hidden (B : Finset (Cube I)) := B ⊕ Relation B
abbrev Slot (J : Type*) (B : Finset (Cube I)) := (J ⊕ Hidden B) × Bool

variable {B : Finset (Cube I)} (a b : J → B) (o : J → ZMod 2)

def auxiliary (r : Relation B) : Cube I → ℝ :=
  (2 : ℝ)⁻¹ • (char r.val.1.val + char r.val.2.1.val +
    char r.val.2.2.1.val - char r.val.2.2.2.val)

/-- The first component is a visible site or an auxiliary site.
The Boolean chooses one of its two signs. -/
def selectors : Slot J B → Cube I → ℝ
  | (.inl j,false) => char (a j).val
  | (.inl j,true) => phase (o j) • char (b j).val
  | (.inr (.inl i),_) => char i.val
  | (.inr (.inr r),_) => auxiliary r

theorem selector_sign (k : Slot J B) (x : Cube I) : Sign (selectors a b o k x) := by
  have sc (u : Cube I) : Sign (char u x) := signed _
  rcases k with ⟨j | i | r,t⟩
  · cases t
    · exact sc _
    · change Sign (phase (o j) * char (b j).val x)
      unfold char
      rw [← phase_mul]
      exact signed _
  · exact sc _
  · change Sign ((2 : ℝ)⁻¹ * (char r.val.1.val x + char r.val.2.1.val x +
      char r.val.2.2.1.val x - char r.val.2.2.2.val x))
    apply (gadget (sc _) (sc _) (sc _) (sc _)).mpr
    rw [char_mul,char_mul,r.property]

theorem exact_spectrum : spectrum (selectors a b o) = (B : Set (Cube I)) := by
  ext u
  constructor
  · rintro ⟨k,nz⟩
    by_contra missing
    have z (i : B) : coeff u (char i.val) = 0 := by
      rw [coeff_char,if_neg (fun e : u = i.val => missing (e.symm ▸ i.property))]
    rcases k with ⟨j | i | r,_|_⟩ <;> simp [selectors,auxiliary,z] at nz
  · intro h
    exact ⟨(.inr (.inl ⟨u,h⟩),false),by simp [selectors,coeff_char]⟩

/-- Linear relations shared by the complete witness table. -/
def presentation {K : Type*} (F : K → Cube I → ℝ) :
    ((Cube I → ℝ) →ₗ[ℝ] ℝ) →ₗ[ℝ] (K → ℝ) where
  toFun T j := T (F j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def read (s : Slot J B → ℝ) (j : J) := s (.inl j,false) * s (.inl j,true)

def Fixed (s : Slot J B → ℝ) := ∀ i : Hidden B, s (.inr i,false) = s (.inr i,true)

def word (τ : Cube I → ZMod 2) (j : J) :=
  phase (o j + (τ (a j).val + τ (b j).val))

theorem only_phases (T : (Cube I → ℝ) →ₗ[ℝ] ℝ)
    (ok : ∀ k, Sign (T (selectors a b o k))) :
    ∃ τ, Respects (B : Set (Cube I)) τ ∧
      read (presentation (selectors a b o) T) = word a b o τ := by
  let τ : Cube I → ZMod 2 := fun x => if T (char x) = 1 then 0 else 1
  have sc (i : B) : Sign (T (char i.val)) := ok (.inr (.inl i),false)
  have repr (i : B) : phase (τ i.val) = T (char i.val) := by
    rcases sc i with e | e <;> norm_num [τ,phase,e]
  refine ⟨τ,?_,?_⟩
  · intro x hx y hy z hz w hw eq
    let r : Relation B := ⟨(⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩,⟨w,hw⟩),eq⟩
    have h : Sign (T (auxiliary r)) := ok (.inr (.inr r),false)
    rw [auxiliary,map_smul,map_sub,map_add,map_add,smul_eq_mul] at h
    apply phase_inj
    rw [phase_mul,phase_mul]
    have e (u) (hu : u ∈ (B : Set (Cube I))) : phase (τ u) = T (char u) := repr ⟨u,hu⟩
    rw [e x hx,e y hy,e z hz,e w hw]
    exact (gadget (sc r.val.1) (sc r.val.2.1) (sc r.val.2.2.1) (sc r.val.2.2.2)).mp h
  · funext j
    change T (char (a j).val) * T (phase (o j) • char (b j).val) = _
    rw [map_smul,smul_eq_mul,word,phase_mul,phase_mul,repr,repr,mul_left_comm]

theorem all_phases (τ : Cube I → ZMod 2) (good : Respects (B : Set (Cube I)) τ) :
    (∀ k, Sign (evaluate τ (selectors a b o k))) ∧
    read (presentation (selectors a b o) (evaluate τ)) = word a b o τ := by
  constructor
  · intro k
    apply sign_preserved good _ (selector_sign a b o k)
    intro u nz
    rw [← exact_spectrum a b o]
    exact ⟨k,nz⟩
  · funext j
    change evaluate τ (char (a j).val) * evaluate τ (phase (o j) • char (b j).val) = _
    rw [map_smul,smul_eq_mul,eval_char,eval_char,word,phase_mul,phase_mul,mul_left_comm]

theorem duplicated (T : (Cube I → ℝ) →ₗ[ℝ] ℝ) :
    Fixed (presentation (selectors a b o) T) := by
  rintro (i | r) <;> rfl

/-- The affine table specified by sums of visible endpoints. -/
def target (x : Cube I) (j : J) :=
  phase (o j) * char ((a j).val + (b j).val) x

theorem selector_read (x : Cube I) :
    read (fun k => selectors a b o k x) = target a b o x := by
  funext j
  change char (a j).val x * (phase (o j) * char (b j).val x) = _
  rw [mul_left_comm,char_mul,target]

variable [Fintype J]

def Accepts (c : Slot J B → ℤ) (s : Slot J B → ℝ) :=
  (∀ k, Sign (s k)) ∧ (∑ k, (c k : ℝ) * s k) = 0

/-- No rigidity hypothesis is needed to realize the complete set of
Freiman phase readings. In particular, the hidden sites are fixed to Z
by the single integer equation itself. -/
theorem freiman_equation :
    ∃ c : Slot J B → ℤ,
      (∀ x, Accepts c (fun k => selectors a b o k x)) ∧
      (∀ s, Accepts c s → Fixed s) ∧
      ∀ w, (∃ s, Accepts c s ∧ read s = w) ↔
        ∃ τ, Respects (B : Set (Cube I)) τ ∧ word a b o τ = w := by
  obtain ⟨c,hc⟩ := one_equation (LinearMap.range (presentation (selectors a b o)))
  have rep (s : Slot J B → ℝ) (ok : Accepts c s) :
      ∃ T, presentation (selectors a b o) T = s := (hc s ok.1).mp ok.2
  refine ⟨c,fun x => ?_,fun s ok => ?_,fun w => ?_⟩
  · have signs := fun k => selector_sign a b o k x
    exact ⟨signs,(hc _ signs).mpr ⟨LinearMap.proj x,rfl⟩⟩
  · obtain ⟨T,rfl⟩ := rep s ok
    exact duplicated a b o T
  · constructor
    · rintro ⟨s,ok,rfl⟩
      obtain ⟨T,rfl⟩ := rep s ok
      obtain ⟨τ,g,e⟩ := only_phases a b o T ok.1
      exact ⟨τ,g,e.symm⟩
    · rintro ⟨τ,g,rfl⟩
      obtain ⟨signs,e⟩ := all_phases a b o τ g
      exact ⟨_,⟨signs,(hc _ signs).mpr ⟨evaluate τ,rfl⟩⟩,e⟩

/-- If the phases respecting all pair sums produce no extra visible
words, one integer equation realizes precisely the target table.
The selectors witnessing every row have joint Walsh spectrum exactly B. -/
theorem exact_table
    (rigid : ∀ τ, Respects (B : Set (Cube I)) τ → ∃ x, word a b o τ = target a b o x) :
    spectrum (selectors a b o) = (B : Set (Cube I)) ∧
    ∃ c : Slot J B → ℤ,
      (∀ x, Accepts c (fun k => selectors a b o k x) ∧
        read (fun k => selectors a b o k x) = target a b o x) ∧
      ∀ s, Accepts c s → Fixed s ∧ ∃ x, read s = target a b o x := by
  obtain ⟨c,ok,hidden,words⟩ := freiman_equation a b o
  refine ⟨exact_spectrum a b o,c,fun x => ⟨ok x,selector_read a b o x⟩,fun s hs => ?_⟩
  obtain ⟨τ,g,e⟩ := (words (read s)).mp ⟨s,hs,rfl⟩
  exact ⟨hidden s hs,e ▸ rigid τ g⟩

assert_kernel_only TetraStereo.Combinatorics.ContactWalshConverse.one_equation
assert_kernel_only TetraStereo.Combinatorics.ContactWalshConverse.gadget
assert_kernel_only TetraStereo.Combinatorics.ContactWalshConverse.selector_sign
assert_kernel_only TetraStereo.Combinatorics.ContactWalshConverse.exact_spectrum
assert_kernel_only TetraStereo.Combinatorics.ContactWalshConverse.only_phases
assert_kernel_only TetraStereo.Combinatorics.ContactWalshConverse.all_phases
assert_kernel_only TetraStereo.Combinatorics.ContactWalshConverse.duplicated
assert_kernel_only TetraStereo.Combinatorics.ContactWalshConverse.selector_read
assert_kernel_only TetraStereo.Combinatorics.ContactWalshConverse.freiman_equation
assert_kernel_only TetraStereo.Combinatorics.ContactWalshConverse.exact_table

end
end TetraStereo.Combinatorics.ContactWalshConverse
