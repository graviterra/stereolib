import TetraStereo.Combinatorics.UniversalMolClarPhysicalDichotomy

/-! # Arbitrary two-spin effects after observing computational spectators

The two outcomes 01 and 10 support all the off-diagonal contrast
on a spectator slice of two balanced ensembles with equal diagonals.
The effect on the pair can be joint and can depend on the entire
measured spectator word.
-/
namespace TetraStereo.Clar.Physical.Probe
open Finset Quantum Inertia Function
open scoped Classical ComplexConjugate
noncomputable section

abbrev Two := Bool × Bool
abbrev PairOp := Obs Two

variable {I : Type*} [DecidableEq I] {i j : Sites I}

def localBits (i j : Sites I) (x : Bits I) : Two := (x i,x j)

def embed (i j : Sites I) (z : Bits I) (p : Two) : Bits I := put i j z p.1 p.2

def slice (i j : Sites I) (z : Bits I) (M : PairOp) : Obs (Bits I) :=
  fun x y => if fixed i j z x ∧ fixed i j z y then M (localBits i j x) (localBits i j y) else 0

theorem local_embed (h : i ≠ j) (z : Bits I) (p : Two) :
    localBits i j (embed i j z p) = p := by
  simp [localBits,embed,put,h]

theorem embed_local (h : i ≠ j) {z x : Bits I} (t : fixed i j z x) :
    embed i j z (localBits i j x) = x := put_recover h t

variable [Fintype I] {r s : ℕ} {A : Ens (Bits I) r} {B : Ens (Bits I) s}

theorem sum_fixed (h : i ≠ j) (z : Bits I) (g : Bits I → ℂ) :
    ∑ x ∈ univ.filter (fixed i j z), g x = ∑ p, g (embed i j z p) := by
  symm
  refine sum_bij (fun p _ => embed i j z p)
    (fun _ _ => mem_filter.mpr ⟨mem_univ _,fixed_put _ _ _ _ _⟩) ?_ ?_ (fun _ _ => rfl)
  · intro p _ q _ e
    change embed i j z p = embed i j z q at e
    rw [←local_embed h z p,←local_embed h z q,e]
  · intro x hx
    exact ⟨_,mem_univ _,embed_local h (mem_filter.mp hx).2⟩

theorem read_slice (h : i ≠ j) (z : Bits I) (A : Ens (Bits I) r) (M : PairOp) :
    read A (slice i j z M) =
      ∑ p, ∑ q, gram A (embed i j z p) (embed i j z q) * M p q := by
  rw [Quantum.read, Quantum.pair, ←sum_subset (subset_univ (univ.filter (fixed i j z)))]
  · rw [sum_fixed h]
    apply sum_congr rfl
    intro p _
    rw [←sum_subset (subset_univ (univ.filter (fixed i j z)))]
    · rw [sum_fixed h]
      simp only [slice,local_embed h,show ∀ q, fixed i j z (embed i j z q) from
        fun _ => fixed_put _ _ _ _ _,true_and,↓reduceIte]
    · intro y _ t
      simp [slice,show ¬fixed i j z y from fun b => t (mem_filter.mpr ⟨mem_univ _,b⟩)]
  · intro x _ t
    simp [slice,show ¬fixed i j z x from fun b => t (mem_filter.mpr ⟨mem_univ _,b⟩)]

def Supported (A : Ens (Bits I) r) := ∀ k, Balanced (ket A k)

theorem drawn {E : I → I → Prop} (p : Support.Drawn E A) : Supported A := by
  intro k x m
  by_contra n
  exact m (Support.member_support (Support.drawn_iff.mp p k) x n).balanced

def shift (A : Ens (Bits I) r) (B : Ens (Bits I) s) (i j : Sites I) (z : Bits I) :=
  gram A (put i j z false true) (put i j z true false) -
  gram B (put i j z false true) (put i j z true false)

omit [DecidableEq I] [Fintype I] in
theorem gram_flip (A : Ens (Bits I) r) (x y : Bits I) :
    conj (gram A x y) = gram A y x := by simp [gram,map_sum,mul_comm]

omit [DecidableEq I] [Fintype I] in
theorem gram_left {x : Bits I} (n : ∀ k, ket A k x = 0) (y : Bits I) : gram A x y = 0 := by
  change ∀ k, A x k = 0 at n
  simp [gram,n]

omit [DecidableEq I] [Fintype I] in
theorem gram_right {y : Bits I} (n : ∀ k, ket A k y = 0) (x : Bits I) : gram A x y = 0 := by
  rw [←gram_flip,gram_left n,map_zero]

theorem read_pair (h : i ≠ j) (z : Bits I) (a : Supported A) (b : Supported B)
    (e : SameZ A B) (M : PairOp) :
    contrast A B (slice i j z M) =
      shift A B i j z * M (false,true) (true,false) +
      conj (shift A B i j z) * M (true,false) (false,true) := by
  rw [contrast,read_slice h,read_slice h,shift,map_sub,gram_flip,gram_flip]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,embed]
  rcases sections h z with m|m|m
  · have pa := fun k => (m _ (a k)).1
    have qa := fun k => (m _ (a k)).2
    have pb := fun k => (m _ (b k)).1
    have qb := fun k => (m _ (b k)).2
    simp only [gram_left pa,gram_left qa,gram_left pb,gram_left qb,gram_right pa,gram_right qa,
      gram_right pb,gram_right qb,zero_mul,add_zero,zero_add,e _]
    ring
  · have pa := fun k => (m _ (a k)).1
    have qa := fun k => (m _ (a k)).2.1
    have ra := fun k => (m _ (a k)).2.2
    have pb := fun k => (m _ (b k)).1
    have qb := fun k => (m _ (b k)).2.1
    have rb := fun k => (m _ (b k)).2.2
    simp only [gram_left pa,gram_left qa,gram_left ra,gram_left pb,gram_left qb,gram_left rb,
      gram_right pa,gram_right qa,gram_right ra,gram_right pb,gram_right qb,gram_right rb,e _]
    ring
  · have pa := fun k => (m _ (a k)).1
    have qa := fun k => (m _ (a k)).2.1
    have ra := fun k => (m _ (a k)).2.2
    have pb := fun k => (m _ (b k)).1
    have qb := fun k => (m _ (b k)).2.1
    have rb := fun k => (m _ (b k)).2.2
    simp only [gram_left pa,gram_left qa,gram_left ra,gram_left pb,gram_left qb,gram_left rb,
      gram_right pa,gram_right qa,gram_right ra,gram_right pb,gram_right qb,gram_right rb,e _]
    ring

assert_kernel_only read_slice
assert_kernel_only drawn
assert_kernel_only read_pair
end
end TetraStereo.Clar.Physical.Probe
