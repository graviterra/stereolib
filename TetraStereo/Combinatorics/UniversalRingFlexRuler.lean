import TetraStereo.KernelOnly
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod

/-!
# A difference basis for compressing comparisons of a single probe

Take the short run of rotations and two long runs at stride m, one
in each orientation. Rounding an exponent up to the next stride makes
it a difference of sampled exponents. Thus a quadratic number of
comparisons is available from a linear number of symbols in the stride.

The calculation works in a possibly larger group. Only the elements
we wish to recover need a two-row normal form. The decoder accepts a
finite set of query addresses and their readings, with no subgroup input.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Flex
open Finset

variable {M Y : Type*} [Group M] [DecidableEq M]

def ruler (r s : M) (m q : ℕ) : Finset M :=
  (range m).image (fun i => r ^ i) ∪
    ((range (q+1)).image (fun k => r ^ (m*k)) ∪
     (range (q+1)).image (fun k => s * r ^ (m*k)))

theorem ruler_count (r s : M) (m q : ℕ) :
    (ruler r s m q).card ≤ m + 2*q + 2 := by
  have le (k : ℕ) (f : ℕ → M) : ((range k).image f).card ≤ k :=
    card_image_le.trans (card_range k).le
  unfold ruler
  refine (card_union_le _ _).trans ((Nat.add_le_add (le _ _)
    ((card_union_le _ _).trans (Nat.add_le_add (le _ _) (le _ _)))).trans ?_)
  omega

theorem ruler_inside {r s : M} {G : Subgroup M} (hr : r ∈ G) (hs : s ∈ G)
    (m q : ℕ) (a : M) (h : a ∈ ruler r s m q) : a ∈ G := by
  simp only [ruler,mem_union,mem_image] at h
  rcases h with ⟨i,_,rfl⟩ | ⟨k,_,rfl⟩ | ⟨k,_,rfl⟩
  · exact G.pow_mem hr i
  · exact G.pow_mem hr _
  · exact G.mul_mem hs (G.pow_mem hr _)

private theorem round_up {j m q : ℕ} (lt : j < m*q) :
    ∃ i k, i < m ∧ k ≤ q ∧ j+i = m*k := by
  have pos : 0 < m := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt lt)
  have low : j/m < q := (Nat.div_lt_iff_lt_mul pos).mpr (by rwa [Nat.mul_comm])
  have small := Nat.mod_lt j pos
  have eq := Nat.mod_add_div j m
  by_cases z : j%m = 0
  · exact ⟨0,j/m,pos,low.le,by omega⟩
  exact ⟨m-j%m,j/m+1,by omega,low,by rw [Nat.mul_succ]; omega⟩

/-- Quotients cover both rows without assuming commutativity or any
relation between the two generators. -/
theorem ruler_cover {m q j : ℕ} {r s g : M} (lt : j < m*q)
    (form : g = r^j ∨ g = s * r^j) :
    ∃ a ∈ ruler r s m q, ∃ b ∈ ruler r s m q, a * b⁻¹ = g := by
  obtain ⟨i,k,hi,hk,eq⟩ := round_up lt
  have short : r^i ∈ ruler r s m q :=
    mem_union.mpr (.inl (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩))
  have long : k ∈ range (q+1) := mem_range.mpr (Nat.lt_succ_of_le hk)
  rcases form with rfl | rfl
  · refine ⟨r^(m*k),mem_union.mpr (.inr (mem_union.mpr (.inl
      (mem_image.mpr ⟨k,long,rfl⟩)))),r^i,short,?_⟩
    rw [mul_inv_eq_iff_eq_mul,← pow_add,eq]
  · refine ⟨s * r^(m*k),mem_union.mpr (.inr (mem_union.mpr (.inr
      (mem_image.mpr ⟨k,long,rfl⟩)))),r^i,short,?_⟩
    rw [mul_inv_eq_iff_eq_mul,mul_assoc,← pow_add,eq]

/-- Acquire the symbols once, retaining the address of each one. -/
def recordRuler [DecidableEq Y] (Q : Finset M) (read : M → Y) : Finset (M × Y) :=
  Q.image fun a => (a,read a)

omit [Group M] in
theorem recordRuler_count [DecidableEq Y] (Q : Finset M) (read : M → Y) :
    (recordRuler Q read).card = Q.card := by
  apply card_image_of_injective
  exact fun _ _ e => congrArg Prod.fst e

/-- All comparisons use only stored readings. -/
def compareRuler [DecidableEq Y] (data : Finset (M × Y)) : Finset M :=
  ((data ×ˢ data).filter (fun p => p.1.2 = p.2.2)).image (fun p => p.1.1 * p.2.1⁻¹)

def decodeRuler [DecidableEq Y] (Q : Finset M) (read : M → Y) : Finset M :=
  compareRuler (recordRuler Q read)

theorem decodeRuler_iff [DecidableEq Y] (Q : Finset M) (read : M → Y) (g : M) :
    g ∈ decodeRuler Q read ↔ ∃ a ∈ Q, ∃ b ∈ Q, read a = read b ∧ a * b⁻¹ = g := by
  constructor
  · intro h
    obtain ⟨⟨u,v⟩,h,e⟩ := mem_image.mp h
    obtain ⟨p,k⟩ := mem_filter.mp h
    obtain ⟨hu,hv⟩ := mem_product.mp p
    change u ∈ recordRuler Q read at hu
    change v ∈ recordRuler Q read at hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    exact ⟨a,ha,b,hb,k,e⟩
  · rintro ⟨a,ha,b,hb,k,e⟩
    have recd (c : M) (h : c ∈ Q) : (c,read c) ∈ recordRuler Q read :=
      mem_image.mpr ⟨c,h,rfl⟩
    exact mem_image.mpr ⟨((a,read a),(b,read b)),mem_filter.mpr
      ⟨mem_product.mpr ⟨recd a ha,recd b hb⟩,k⟩,e⟩

theorem ruler_exact [DecidableEq Y] {n m q : ℕ} {r s : M} {H : Subgroup M}
    (read : M → Y) (size : n ≤ m*q)
    (form : ∀ g ∈ H, ∃ j : ℕ, j < n ∧ (g = r^j ∨ g = s * r^j))
    (faith : ∀ a ∈ ruler r s m q, ∀ b ∈ ruler r s m q, read a = read b ↔ a * b⁻¹ ∈ H)
    (g : M) : g ∈ decodeRuler (ruler r s m q) read ↔ g ∈ H := by
  rw [decodeRuler_iff]
  constructor
  · rintro ⟨a,ha,b,hb,e,rfl⟩
    exact (faith a ha b hb).mp e
  intro hg
  obtain ⟨j,hj,f⟩ := form g hg
  obtain ⟨a,ha,b,hb,e⟩ := ruler_cover (hj.trans_le size) f
  exact ⟨a,ha,b,hb,(faith a ha b hb).mpr (e.symm ▸ hg),e⟩

/-- Taking m to be the least integer with n ≤ m² gives a square-root
reading bound. For the right action by reindexing tables, query the
probe at the inverse of each address. -/
theorem ruler_square [DecidableEq Y] {n m : ℕ} {r s : M} {H : Subgroup M}
    (read : M → Y) (size : n ≤ m^2)
    (form : ∀ g ∈ H, ∃ j : ℕ, j < n ∧ (g = r^j ∨ g = s * r^j))
    (faith : ∀ a ∈ ruler r s m m, ∀ b ∈ ruler r s m m, read a = read b ↔ a * b⁻¹ ∈ H) :
    (ruler r s m m).card ≤ 3*m + 2 ∧
      ∀ g : M, g ∈ decodeRuler (ruler r s m m) read ↔ g ∈ H := by
  refine ⟨?_,ruler_exact read (by simpa only [pow_two] using size) form faith⟩
  have := ruler_count r s m m
  omega

assert_kernel_only ruler_count
assert_kernel_only ruler_inside
assert_kernel_only ruler_cover
assert_kernel_only recordRuler_count
assert_kernel_only decodeRuler_iff
assert_kernel_only ruler_exact
assert_kernel_only ruler_square

end TetraStereo.Combinatorics.RingBoundary.Flex
