import TetraStereo.Combinatorics.UniversalMolClarTorCostPeel

/-! # The two local support conditions

Use the actual bipartite bit convention. On each patch the code
support is exactly P or one (but not both) of Q and R. Its first
consequence, P or all common dimers, follows from tests of pairs
of possible defects and passes to arbitrary physical rivals.
-/
namespace TetraStereo.Clar.TorCost.Locality
open Finset Inertia Letter Quantum Torus
open scoped Classical ComplexConjugate
noncomputable section

open Circle (pStar qStar rStar)
variable {h i n : ℕ}

abbrev Loc (h : ℕ) := Sites (Idx h)
abbrev J := Circle.Site
abbrev Drawing := Equiv.Perm J
abbrev left (j : Fin h) (a : J) : Loc h := .inl (j,a)
abbrev right (j : Fin h) (a : J) : Loc h := .inr (j,a)
abbrev Weight (h : ℕ) := Law (Loc h)

def bondOK (j : Fin h) (D : Drawing) (a : J) (x : Torus.State h) :=
  x (left j (D a)) = !(x (right j a))

def obeys (j : Fin h) (D : Drawing) (x : Torus.State h) :=
  ∀ a, bondOK j D a x

def common (a : J) := qStar a = rStar a

def fixed (j : Fin h) (x : Torus.State h) :=
  ∀ a, common a → bondOK j qStar a x

def branchOK (j : Fin h) (x : Torus.State h) :=
  (obeys j qStar x ∨ obeys j rStar x) ∧ ¬(obeys j qStar x ∧ obeys j rStar x)

def allowed (j : Fin h) (x : Torus.State h) := obeys j pStar x ∨ branchOK j x

def Broad (j : Fin h) (p : Weight h) :=
  ∀ x, p x ≠ 0 → obeys j pStar x ∨ fixed j x

def Exact (j : Fin h) (p : Weight h) :=
  ∀ x, p x ≠ 0 → allowed j x

variable {j : Fin h} {x : Torus.State h} {p q : Weight h}

theorem branches (e : obeys j qStar x ∨ obeys j rStar x) : fixed j x := by
  intro a u
  rcases e with e|e
  · exact e a
  · rw [bondOK,u]
    exact e a

theorem Exact.broad (e : Exact j p) : Broad j p :=
  fun x m => (e x m).imp_right (fun b => branches b.1)

theorem bond_present (D : Drawing) :
    Bonds.bond D (slice x j) ≠ 0 ↔ obeys j D x :=
  ⟨fun n => by_contra fun q => n (Star.bond_off q),fun g => Star.bond_ne g⟩

theorem residual_present :
    localKet true (slice x j) ≠ 0 ↔ branchOK j x := by
  change unitV * (Bonds.bond qStar (slice x j) - Bonds.bond rStar (slice x j)) ≠ 0 ↔ _
  rw [mul_ne_zero_iff,and_iff_right unitV_ne,sub_ne_zero]
  by_cases a : obeys j qStar x
  · by_cases b : obeys j rStar x
    · rw [Star.bond_of (show Star.accepts qStar (slice x j) from a),
        Star.bond_of (show Star.accepts rStar (slice x j) from b)]
      simp [branchOK,a,b]
    · rw [Star.bond_off (show ¬ Star.accepts rStar (slice x j) from b),bond_present]
      simp [branchOK,a,b]
  · rw [Star.bond_off (show ¬ Star.accepts qStar (slice x j) from a),ne_comm,bond_present]
    simp [branchOK,a]

theorem active : allowed j x ↔ ∃ b, localKet b (slice x j) ≠ 0 := by
  rw [allowed,← bond_present,← residual_present]
  constructor
  · rintro (u|u)
    · exact ⟨false,u⟩
    · exact ⟨true,u⟩
  · rintro ⟨_|_,u⟩
    · exact .inl u
    · exact .inr u

theorem active_all : (∀ j, allowed j x) ↔ ∃ s : Label h, code s x ≠ 0 := by
  simp only [active,code,prod_ne_zero_iff,mem_univ,forall_true_left]
  exact Classical.skolem

theorem exact_code (j : Fin h) (A : Ens (Label h) i) : Exact j (law (Torus.prepare A)) := by
  intro x m
  have e : ∃ s, code s x ≠ 0 := by
    by_contra! n
    exact m ((law_eq_zero _ _).mpr (prepare_off A n))
  exact active_all.mpr e j

theorem two_bad {U : Finset (Loc h)} {a b c d : Loc h} (g : TestsOn U p q)
    (z : ∀ x, 0 ≤ p x) (w : ∀ x, 0 ≤ q x) (a' : a ∈ U) (b' : b ∈ U)
    (c' : c ∈ U) (d' : d ∈ U)
    (e : ∀ x, p x ≠ 0 → x a = !(x b) ∨ x c = !(x d)) :
    ∀ y, q y ≠ 0 → y a = !(y b) ∨ y c = !(y d) := by
  let S : Finset (Loc h) := {a,b,c,d}
  have l : S.card ≤ 4 := by
    have h₁ := card_insert_le a ({b,c,d} : Finset (Loc h))
    have h₂ := card_insert_le b ({c,d} : Finset (Loc h))
    have h₃ : ({c,d} : Finset (Loc h)).card ≤ 2 := card_le_two
    unfold S
    omega
  have u : S ⊆ U := by simp [S,insert_subset_iff,a',b',c',d']
  let F := fun x : Torus.State h => ¬ (x a = !(x b) ∨ x c = !(x d))
  have v : Absent p F := fun x n => by_contra fun k => n (e x k)
  have t : Absent q F := g.excludes z w u l (by
    intro x y k
    unfold F
    rw [k a (by simp [S]),k b (by simp [S]),k c (by simp [S]),k d (by simp [S])]) v
  exact fun y n => by_contra fun k => n (t y k)

theorem broad_rival {A : Ens (Label h) i} {B : Ens (Torus.State h) n}
    (g : TestsOn univ (law (Torus.prepare A)) (law B)) (j : Fin h) : Broad j (law B) := by
  intro y n
  apply or_iff_not_imp_left.mpr
  intro v a u
  obtain ⟨k,m⟩ := not_forall.mp v
  exact (two_bad g (law_nonneg _) (law_nonneg _) (mem_univ (left j (pStar k)))
    (mem_univ (right j k)) (mem_univ (left j (qStar a))) (mem_univ (right j a))
    (fun x l => ((exact_code j A).broad x l).imp (· k) (· a u)) y n).resolve_left m

assert_kernel_only active_all
assert_kernel_only exact_code
assert_kernel_only broad_rival
end
end TetraStereo.Clar.TorCost.Locality
