import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TetraStereo.KernelOnly

/-! # Pair collisions and the binary rank of tetrads

Each independent tetrad uses three directions. At a given direction,
subtract one reference pair from all other pairs. These differences
span the collision rows and cost one fewer generator than there are
pairs. Double counting works even when some directions are absent.
-/

namespace TetraStereo.Combinatorics.ContactCollisions

open Finset Module
open scoped Classical
noncomputable section

variable {G : Type*} [AddCommGroup G] {B : Finset G} {d : G}

def point (x : G) : G → ZMod 2 := fun y => if x = y then 1 else 0

def incidence (p : Finset G) := ∑ x ∈ p, point x

def direction (p : Finset G) := ∑ x ∈ p, x

def directions (B : Finset G) := (B.powersetCard 2).image direction

def pairs (B : Finset G) (d : G) := (B.powersetCard 2).filter fun p => direction p = d

def Uses (B : Finset G) (v : G → ZMod 2) (d : G) : Prop :=
  ∃ p ∈ pairs B d, ∃ q ∈ pairs B d, v = incidence p - incidence q

/-- Four distinct points, written as two parallel pairs. -/
def tetrads (B : Finset G) : Set (G → ZMod 2) :=
  {v | ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ e ∈ B,
    a ≠ b ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧ c ≠ e ∧
    a + b = c + e ∧ v = (point a + point b) + (point c + point e)}

def tetradRank (B : Finset G) := finrank (ZMod 2) (Submodule.span (ZMod 2) (tetrads B))

private theorem pair_mem {x y : G} (hx : x ∈ B) (hy : y ∈ B) (ne : x ≠ y) :
    ({x,y} : Finset G) ∈ pairs B (x+y) := by
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,card_pair ne⟩,?_⟩
  · exact insert_subset hx (singleton_subset_iff.mpr hy)
  · simp [direction,ne]

private theorem collision {a b c e : G} (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B)
    (he : e ∈ B) (ab : a ≠ b) (ce : c ≠ e) (eq : a+b = c+e) :
    Uses B ((point a + point b) + (point c + point e)) (a+b) := by
  refine ⟨{a,b},pair_mem ha hb ab,{c,e},eq.symm ▸ pair_mem hc he ce,?_⟩
  have neg (v : G → ZMod 2) : -v = v := by
    funext i
    exact (show ∀ z : ZMod 2, -z = z by decide) (v i)
  simp [incidence,ab,ce,sub_eq_add_neg,neg]

/-- The three partitions into parallel pairs give distinct directions. -/
theorem three (binary : ∀ x : G, x + x = 0) {v : G → ZMod 2} (hv : v ∈ tetrads B) :
    3 ≤ ((directions B).filter (Uses B v)).card := by
  obtain ⟨a,ha,b,hb,c,hc,e,he,ab,ac,ae,bc,be,ce,eq,rfl⟩ := hv
  have swap (x y z w : G) (h : x+y = z+w) : x+z = y+w := by
    have h' := congrArg (fun t => t + (y+z)) h
    change x+y+(y+z) = z+w+(y+z) at h'
    rw [← add_assoc,add_assoc x y y,binary,add_zero,add_comm y z,
      add_add_add_comm z w,binary,zero_add,add_comm w y] at h'
    exact h'
  have ub := collision ha hb hc he ab ce eq
  have uc := collision ha hc hb he ac be (swap _ _ _ _ eq)
  have ue := collision ha he hb hc ae bc (swap _ _ _ _ (eq.trans (add_comm c e)))
  rw [add_add_add_comm (point a) (point c)] at uc
  rw [add_add_add_comm (point a) (point e),add_comm (point e)] at ue
  have mem {v : G → ZMod 2} {t : G} (h : Uses B v t) :
      t ∈ (directions B).filter (Uses B v) := by
    exact mem_filter.mpr ⟨mem_image.mpr ⟨h.choose,mem_filter.mp h.choose_spec.1⟩,h⟩
  have sz : ({a+b,a+c,a+e} : Finset G).card = 3 :=
    card_eq_three.mpr ⟨_,_,_,fun h => bc (add_left_cancel h),fun h => be (add_left_cancel h),
      fun h => ce (add_left_cancel h),rfl⟩
  exact sz ▸ card_le_card (insert_subset (mem ub)
    (insert_subset (mem uc) (singleton_subset_iff.mpr (mem ue))))

variable [Fintype G]

/-- One reference pair can be omitted from the generators in each
occupied direction, regardless of how many collisions occur there. -/
theorem capacity {T : Finset (G → ZMod 2)} (ind : LinearIndepOn (ZMod 2) id (T : Set (G → ZMod 2)))
    (hd : d ∈ directions B) :
    (T.filter fun v => Uses B v d).card + 1 ≤ (pairs B d).card := by
  obtain ⟨r,hr,eq⟩ := mem_image.mp hd
  have ref : r ∈ pairs B d := mem_filter.mpr ⟨hr,eq⟩
  let A := T.filter fun v => Uses B v d
  let S := ((pairs B d).erase r).image fun p => incidence p - incidence r
  let L := Submodule.span (ZMod 2) (S : Set (G → ZMod 2))
  have step (p) (hp : p ∈ pairs B d) : incidence p - incidence r ∈ L := by
    by_cases ne : p = r
    · rw [ne,sub_self]
      exact L.zero_mem
    · exact Submodule.subset_span (mem_image.mpr ⟨p,mem_erase.mpr ⟨ne,hp⟩,rfl⟩)
  have sub : Submodule.span (ZMod 2) (A : Set (G → ZMod 2)) ≤ L := by
    refine Submodule.span_le.mpr ?_
    intro v hv
    obtain ⟨p,hp,q,hq,rfl⟩ := (mem_filter.mp hv).2
    have h := L.sub_mem (step p hp) (step q hq)
    rwa [sub_sub_sub_cancel_right] at h
  have ia : LinearIndepOn (ZMod 2) id (A : Set (G → ZMod 2)) :=
    ind.mono fun _ hv => (mem_filter.mp hv).1
  have bound : A.card ≤ ((pairs B d).erase r).card := calc
    A.card = finrank (ZMod 2) (Submodule.span (ZMod 2) (A : Set (G → ZMod 2))) :=
      (finrank_span_finset_eq_card ia).symm
    _ ≤ finrank (ZMod 2) L := Submodule.finrank_mono sub
    _ ≤ S.card := finrank_span_finset_le_card S
    _ ≤ _ := card_image_le
  exact (Nat.add_le_add_right bound 1).trans_eq (card_erase_add_one ref)

/-- No covering hypothesis is needed when counting just the represented directions. -/
theorem rank_bound (binary : ∀ x : G, x + x = 0) (B : Finset G) :
    (directions B).card + 3 * tetradRank B ≤ B.card.choose 2 := by
  obtain ⟨T,sub,size,_,ind⟩ := Submodule.exists_finset_span_eq_linearIndepOn (ZMod 2) (tetrads B)
  have lo := sum_le_sum (s := T) fun v hv => three binary (sub hv)
  have hi := sum_le_sum (s := directions B) fun d hd => capacity ind hd
  have count : (∑ d ∈ directions B, (pairs B d).card) = B.card.choose 2 := by
    rw [← card_powersetCard]
    exact (card_eq_sum_card_image direction (B.powersetCard 2)).symm
  rw [sum_const,smul_eq_mul] at lo
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,count] at hi
  simp only [card_filter] at lo hi
  rw [sum_comm,mul_comm T.card,size] at lo
  unfold tetradRank
  omega

/-- SX2 under the two explicit SX1 assumptions. -/
theorem simplex {k : ℕ} (binary : ∀ x : G, x + x = 0) (size : Fintype.card G = 2^k)
    (cover : ∀ d : G, d ≠ 0 → ∃ a ∈ B, ∃ b ∈ B, a+b = d)
    (rank : tetradRank B = B.card - 1 - k) :
    2^k - 1 + 3 * (B.card - 1 - k) ≤ B.card.choose 2 := by
  have sub : (univ : Finset G).erase 0 ⊆ directions B := by
    intro d hd
    have nz := (mem_erase.mp hd).1
    obtain ⟨x,hx,y,hy,rfl⟩ := cover d nz
    have ne : x ≠ y := fun eq => nz (by rw [eq,binary])
    exact mem_image.mpr ⟨{x,y},mem_filter.mp (pair_mem hx hy ne)⟩
  have bound := card_le_card sub
  rw [card_erase_of_mem (mem_univ _),card_univ,size] at bound
  rw [← rank]
  exact (Nat.add_le_add_right bound _).trans (rank_bound binary B)

/-- Lower bounds from SX2 alone, before any finite search or classification. -/
def numericalBound (k : Fin 8) : ℕ := [0, 2, 3, 5, 7, 10, 14, 19].get k

theorem small_ranks {k : Fin 8} (binary : ∀ x : G, x + x = 0) (size : Fintype.card G = 2^k.val)
    (cover : ∀ d : G, d ≠ 0 → ∃ a ∈ B, ∃ b ∈ B, a+b = d)
    (rank : tetradRank B = B.card - 1 - k.val) :
    numericalBound k ≤ B.card := by
  by_cases small : B.card < 19
  · have table : ∀ i : Fin 8, ∀ m : Fin 19,
        2^i.val - 1 + 3 * (m.val - 1 - i.val) ≤ m.val * (m.val - 1) / 2 →
        numericalBound i ≤ m.val := by decide +kernel
    have h := simplex binary size cover rank
    rw [Nat.choose_two_right] at h
    exact table k ⟨B.card,small⟩ h
  · have maxBound : ∀ i : Fin 8, numericalBound i ≤ 19 := by decide +kernel
    exact (maxBound k).trans (le_of_not_gt small)

assert_kernel_only TetraStereo.Combinatorics.ContactCollisions.three
assert_kernel_only TetraStereo.Combinatorics.ContactCollisions.capacity
assert_kernel_only TetraStereo.Combinatorics.ContactCollisions.rank_bound
assert_kernel_only TetraStereo.Combinatorics.ContactCollisions.simplex
assert_kernel_only TetraStereo.Combinatorics.ContactCollisions.small_ranks

end
end TetraStereo.Combinatorics.ContactCollisions
