import TetraStereo.Combinatorics.UniversalPathTranscript
import TetraStereo.Combinatorics.UniversalPathReach

/-!
# A universal observation radius requires all unordered pairs

The witnesses are injective and have distinct projections on a parabola.
More generally, any set of mutually unmeasured sites may each carry a sign.
Other sites stay in one plane. Every reading of a pair of lifted sites
reports exactly the parity of its endpoint signs.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Path.Transcript
open HexagonStrip Atlas.Height
noncomputable section
open Classical

variable {I : Type} (x : I → ℝ) (S : Set I)

def point (z : I → ℝ) (i : I) : V := !₂[x i, (x i)^2, z i]

def height (b : S → Bool) (i : I) : ℝ :=
  if h : i ∈ S then (if b ⟨i,h⟩ then -1 else 1) else 0

def reading (b : S → Bool) := table (point x (height S b))

theorem xyz (u v : V) :
    ‖u-v‖^2 = (u 0-v 0)^2 + (u 1-v 1)^2 + (u 2-v 2)^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  simp only [Real.norm_eq_abs,sq_abs]
  rfl

theorem simple (hx : Function.Injective x) (z : I → ℝ) : Function.Injective (point x z) := by
  intro i j e
  apply hx
  exact congrArg (fun v : V => v 0) e

theorem metric (z : I → ℝ) (i j : I) : table (point x z) i j =
    (x i - x j)^2 + ((x i)^2 - (x j)^2)^2 + (z i - z j)^2 := by
  rw [table,xyz]
  rfl

def parity (b : S → Bool) (i j : I) : Bool :=
  if h : i ∈ S then
    if k : j ∈ S then b ⟨i,h⟩ ^^ b ⟨j,k⟩ else false
  else false

theorem reading_iff (b c : S → Bool) (i j : I) :
    reading x S b i j = reading x S c i j ↔ parity S b i j = parity S c i j := by
  simp only [reading,metric,add_right_inj]
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · simp only [height,parity,dif_pos hi,dif_pos hj]
      cases b ⟨i,hi⟩ <;> cases b ⟨j,hj⟩ <;> cases c ⟨i,hi⟩ <;> cases c ⟨j,hj⟩ <;> norm_num
    simp only [height,parity,dif_pos hi,dif_neg hj]
    cases b ⟨i,hi⟩ <;> cases c ⟨i,hi⟩ <;> norm_num
  by_cases hj : j ∈ S
  · simp only [height,parity,dif_neg hi,dif_pos hj]
    cases b ⟨j,hj⟩ <;> cases c ⟨j,hj⟩ <;> norm_num
  simp [height,parity,hi,hj]

def Independent (E : I → I → Prop) :=
  ∀ i j, E i j → i ∈ S → j ∈ S → i = j

theorem invisible {E : I → I → Prop} (silent : Independent S E) (b c : S → Bool) :
    ∀ i j, E i j → reading x S b i j = reading x S c i j := by
  intro i j ij
  rw [reading_iff]
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · obtain rfl := silent i j ij hi hj
      simp [parity,hi]
    simp [parity,hj]
  simp [parity,hi]

def Universal (E : I → I → Prop) :=
  ∀ p q : I → V, Function.Injective p → Function.Injective q →
    (∀ i j, E i j → table p i j = table q i j) → table p = table q

theorem universal_iff [Finite I] (E : I → I → Prop) :
    Universal E ↔ ∀ i j, i ≠ j → E i j ∨ E j i := by
  constructor
  · intro recover i j ne
    by_contra! miss
    let A : Set I := {i,j}
    have silent : Independent A E := by
      intro u v uv hu hv
      simp only [A,Set.mem_insert_iff,Set.mem_singleton_iff] at hu hv
      rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> tauto
    let e := Finite.equivFin I
    let t (i : I) : ℝ := (e i).val
    have inj : Function.Injective t := by
      intro u v h
      apply e.injective
      apply Fin.ext
      unfold t at h
      exact_mod_cast h
    let b (_ : A) := false
    let c (u : A) := decide (u.val = i)
    have h := recover _ _ (simple t inj _) (simple t inj _) (invisible t A silent b c)
    have change := (reading_iff t A b c i j).mp (congrFun (congrFun h i) j)
    simp [parity,A,b,c,ne.symm] at change
  intro full p q _ _ agree
  funext i j
  by_cases eq : i = j
  · simp [eq,table]
  rcases full i j eq with h|h
  · exact agree i j h
  simpa only [table,norm_sub_rev (p j) (p i),norm_sub_rev (q j) (q i)] using agree j i h

theorem radius_iff [Finite I] (E : I → I → Prop) (r : ℕ) :
    Universal (Reach.Near E r) ↔ ∀ i j, Reach.Near E r i j := by
  rw [universal_iff]
  constructor
  · intro h i j
    by_cases e : i = j
    · subst j
      exact ⟨0,Nat.zero_le _,fun _ => i,fun _ k => by omega,.inl ⟨rfl,rfl⟩⟩
    rcases h i j e with ok|⟨m,hm,w,walk,ends⟩
    · exact ok
    exact ⟨m,hm,w,walk,ends.symm⟩
  exact fun h i j _ => .inl (h i j)

assert_kernel_only simple
assert_kernel_only reading_iff
assert_kernel_only invisible
assert_kernel_only universal_iff
assert_kernel_only radius_iff
end
end TetraStereo.Combinatorics.UniversalStereo.Path.Transcript
