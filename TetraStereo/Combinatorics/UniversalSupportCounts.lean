import TetraStereo.KernelOnly
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!
# Counting all signed lifts from the yes/no support table

A fixed system is an additive subgroup of integer assignments closed
under halving even assignments. The active coordinates have values ±1,
the others zero. Splitting a pair into its agreement and disagreement
parts gives a convolution identity on subsets of the active coordinates.
-/
noncomputable section
namespace TetraStereo.Combinatorics.Universal.SupportCounts
open Finset
variable {I : Type}

/-- The kernel of a homomorphism to a group without 2-torsion has this property. -/
def Halves (M : AddSubgroup (I → ℤ)) : Prop := ∀ x, x + x ∈ M → x ∈ M

theorem kernel_halves {G : Type} [AddCommGroup G] (f : (I → ℤ) →+ G)
    (h : ∀ y : G, y + y = 0 → y = 0) : Halves f.ker := by
  intro x hx
  apply h
  rw [← map_add]
  exact hx

variable [DecidableEq I]

def Active (A : Finset I) (x : I → ℤ) : Prop :=
  ∀ i, if i ∈ A then x i = 1 ∨ x i = -1 else x i = 0

abbrev Row (M : AddSubgroup (I → ℤ)) (A : Finset I) :=
  {x : I → ℤ // x ∈ M ∧ Active A x}

variable {M : AddSubgroup (I → ℤ)} {A : Finset I}

abbrev Parts (M : AddSubgroup (I → ℤ)) (A : Finset I) :=
  Σ B : A.powerset, Row M B.val × Row M (A \ B.val)

theorem join_active {B : Finset I} (h : B ⊆ A) {u v : I → ℤ}
    (hu : Active B u) (hv : Active (A \ B) v) :
    Active A (u + v) ∧ Active A (u - v) := by
  constructor <;> intro i <;> specialize hu i <;> specialize hv i <;>
    by_cases hb : i ∈ B
  all_goals
    first
    | have ha := h hb
      simp [ha,hb] at hu hv ⊢
      omega
    | by_cases ha : i ∈ A <;> simp [ha,hb] at hu hv ⊢ <;> omega

def join : Parts M A → Row M A × Row M A
  | ⟨B,u,v⟩ =>
    let act := join_active (mem_powerset.mp B.property) u.property.2 v.property.2
    (⟨u.val + v.val,M.add_mem u.property.1 v.property.1,act.1⟩,
     ⟨u.val - v.val,M.sub_mem u.property.1 v.property.1,act.2⟩)

theorem join_injective : Function.Injective (join (M := M) (A := A)) := by
  rintro ⟨B,u,v⟩ ⟨C,s,t⟩ he
  have plus := congrArg (fun z => z.1.val) he
  have minus := congrArg (fun z => z.2.val) he
  change u.val + v.val = s.val + t.val at plus
  change u.val - v.val = s.val - t.val at minus
  have uv : u.val = s.val ∧ v.val = t.val := by
    constructor <;> funext i <;> have h := congrFun plus i <;> have g := congrFun minus i <;>
      simp only [Pi.add_apply,Pi.sub_apply] at h g <;> omega
  have bc : B = C := by
    apply Subtype.ext
    ext i
    have a := u.property.2 i
    have b := s.property.2 i
    rw [uv.1] at a
    split at a <;> split at b <;> first | tauto | omega
  subst C
  obtain ⟨rfl,rfl⟩ : u = s ∧ v = t := ⟨Subtype.ext uv.1, Subtype.ext uv.2⟩
  rfl

theorem join_surjective (h : Halves M) : Function.Surjective (join (M := M) (A := A)) := by
  rintro ⟨x,y⟩
  let B := A.filter fun i => x.val i = y.val i
  let u := fun i => if x.val i = y.val i then x.val i else 0
  let v := fun i => if x.val i = y.val i then 0 else x.val i
  have split_sign : ∀ i, Active A x.val → Active A y.val →
      x.val i = y.val i ∨ x.val i = -y.val i := by
    intro i hx hy
    specialize hx i
    specialize hy i
    split at hx <;> split at hy <;> first | omega | contradiction
  have opp (i) := split_sign i x.property.2 y.property.2
  have plus : u + v = x.val := by
    funext i
    simp only [Pi.add_apply,u,v]
    split <;> omega
  have minus : u - v = y.val := by
    funext i
    have := opp i
    simp only [Pi.sub_apply,u,v]
    split <;> omega
  have hu : u ∈ M := by
    apply h
    have e : u + u = x.val + y.val := by rw [← plus,← minus]; abel
    rw [e]
    exact M.add_mem x.property.1 y.property.1
  have hv : v ∈ M := by
    have e : v = x.val - u := by rw [← plus]; abel
    rw [e]
    exact M.sub_mem x.property.1 hu
  have su : Active B u ∧ Active (A \ B) v := by
    constructor <;> intro i <;> have hx := x.property.2 i <;>
      by_cases ha : i ∈ A <;> by_cases eq : x.val i = y.val i <;>
      simp [B,ha,eq,u,v] at hx ⊢ <;> omega
  refine ⟨⟨⟨B,mem_powerset.mpr (filter_subset _ _)⟩,⟨u,hu,su.1⟩,⟨v,hv,su.2⟩⟩,?_⟩
  exact Prod.ext (Subtype.ext plus) (Subtype.ext minus)

assert_kernel_only join_injective
assert_kernel_only join_surjective

variable [Fintype I]

instance row_finite (M : AddSubgroup (I → ℤ)) (A : Finset I) : Fintype (Row M A) := by
  apply Fintype.ofInjective (fun r : Row M A => fun i => decide (r.val i = 1))
  intro x y h
  apply Subtype.ext
  funext i
  have hx := x.property.2 i
  have hy := y.property.2 i
  have e := congrFun h i
  by_cases hi : i ∈ A <;> simp [hi] at hx hy e <;> omega

def N (M : AddSubgroup (I → ℤ)) (A : Finset I) := Fintype.card (Row M A)

@[simp] theorem empty (M : AddSubgroup (I → ℤ)) : N M ∅ = 1 := by
  let z : Row M ∅ := ⟨0,M.zero_mem,by intro i; simp⟩
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨z,fun x => ?_⟩
  apply Subtype.ext
  funext i
  simpa [z] using x.property.2 i

theorem convolution (h : Halves M) (A : Finset I) :
    N M A ^ 2 = ∑ B ∈ A.powerset, N M B * N M (A \ B) := by
  have e : Parts M A ≃ Row M A × Row M A :=
    Equiv.ofBijective join ⟨join_injective,join_surjective h⟩
  rw [pow_two, ← sum_attach,attach_eq_univ]
  simpa only [Parts,Fintype.card_prod,Fintype.card_sigma,N] using (Fintype.card_congr e).symm

def cross (M : AddSubgroup (I → ℤ)) (A : Finset I) :=
  ∑ B ∈ (A.powerset.erase ∅).erase A, N M B * N M (A \ B)

theorem square (h : Halves M) (ha : A ≠ ∅) :
    N M A ^ 2 = 2 * N M A + cross M A := by
  have hem : (∅ : Finset I) ∈ A.powerset := mem_powerset.mpr (empty_subset _)
  have hA : A ∈ A.powerset.erase ∅ := mem_erase.mpr ⟨ha,mem_powerset.mpr (Subset.refl _)⟩
  rw [convolution h,← add_sum_erase _ _ hem,← add_sum_erase _ _ hA]
  simp [cross,two_mul,add_assoc]

theorem square_test (h : Halves M) (ha : A ≠ ∅) (existsRow : N M A ≠ 0) :
    (N M A - 1)^2 = 1 + cross M A := by
  have g := square h ha
  have h1 : N M A - 1 + 1 = N M A := by omega
  generalize N M A - 1 = t at h1 ⊢
  rw [← h1] at g
  nlinarith

theorem cross_eq {P : AddSubgroup (I → ℤ)}
    (ih : ∀ B, B ⊂ A → N M B = N P B) : cross M A = cross P A := by
  unfold cross
  apply sum_congr rfl
  intro B hb
  obtain ⟨ne,h'⟩ := mem_erase.mp hb
  obtain ⟨hn,hs⟩ := mem_erase.mp h'
  have sub := mem_powerset.mp hs
  have lt : B ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩
  have diff : A \ B ⊂ A := by
    refine ⟨sdiff_subset,fun g => ?_⟩
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hn
    exact (mem_sdiff.mp (g (sub hi))).2 hi
  rw [ih _ lt,ih _ diff]

theorem determines {P : AddSubgroup (I → ℤ)} (h : Halves M) (g : Halves P)
    (same : ∀ B, N M B = 0 ↔ N P B = 0) (A : Finset I) : N M A = N P A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases ha : A = ∅
    · simp [ha]
    by_cases hm : N M A = 0
    · exact hm.trans ((same A).mp hm).symm
    have hp := mt (same A).mpr hm
    have eq : (N M A - 1)^2 = (N P A - 1)^2 := by
      rw [square_test h ha hm,square_test g ha hp,cross_eq ih]
    have e : N M A - 1 = N P A - 1 := by
      rcases lt_trichotomy (N M A - 1) (N P A - 1) with lt | he | lt
      · exact ((Nat.pow_lt_pow_left lt (by decide : 2 ≠ 0)).ne eq).elim
      · exact he
      · exact ((Nat.pow_lt_pow_left lt (by decide : 2 ≠ 0)).ne eq.symm).elim
    omega

assert_kernel_only kernel_halves
assert_kernel_only convolution
assert_kernel_only square_test
assert_kernel_only determines

end TetraStereo.Combinatorics.Universal.SupportCounts
