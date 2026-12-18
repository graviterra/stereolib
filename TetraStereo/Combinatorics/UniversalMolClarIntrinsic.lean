import TetraStereo.Combinatorics.UniversalMolClarFactors

/-! # A count of nonreal blocks without a choice of factorization -/
namespace TetraStereo.Clar
open Finset MvPolynomial
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} {f p q : Poly (Sites I)} {x : Bits I} {n m : ℕ}

theorem Based.prime_eq (bp : Based (pt x) p) (bq : Based (pt x) q)
    (hp : Prime p) (hq : Prime q) (d : p ∣ q) : p = q := by
  obtain ⟨r,rfl⟩ := d
  have e := unit_unique (bq.quotient bp)
    ((hq.irreducible.isUnit_or_isUnit rfl).resolve_left hp.not_unit)
  rw [e,mul_one]

theorem Split.covers (r : Split (pt x) f n) :
    ∃ s : Finset (Poly (Sites I)), s.card ≤ n ∧
      ∀ p, Part (pt x) f p → Prime p → p ∈ s := by
  induction r with
  | one =>
    refine ⟨∅,Nat.zero_le _,fun p h u => ?_⟩
    exact (u.not_unit (isUnit_of_dvd_one h.2.2)).elim
  | real h b k _ ih =>
    obtain ⟨s,hs,e⟩ := ih
    refine ⟨s,hs,fun p hp u => ?_⟩
    rcases u.dvd_or_dvd hp.2.2 with d|d
    · exact (hp.2.1 (by rw [hp.1.prime_eq b u h d,k])).elim
    · exact e _ ⟨hp.1,hp.2.1,d⟩ u
  | @pair v _ _ h b _ _ ih =>
    obtain ⟨s,hs,e⟩ := ih
    refine ⟨insert v s,(card_insert_le ..).trans (Nat.succ_le_succ hs),fun p hp u => ?_⟩
    rcases u.dvd_or_dvd hp.2.2 with d|d
    · exact mem_insert.mpr (.inl (hp.1.prime_eq b u h d))
    · exact mem_insert_of_mem (e _ ⟨hp.1,hp.2.1,d⟩ u)

variable [Fintype I]
theorem Part.uses (t : Thin f) (b : Based (pt x) f) (h : Part (pt x) f p) :
    p.vars.Nonempty := by
  by_contra! none
  apply h.2.1
  obtain ⟨q,rfl⟩ := h.2.2
  have tp := Thin.right (by rwa [mul_comm]) (b.quotient h.1) h.1
  apply corners_ext (fun i => by rw [degBar]; exact tp i) tp
  intro z
  rw [evalBar (realGrid (point_grid z)),onVars (p := p) (h := pt x)
    (by simp [none]),show eval (pt x) p = 1 from h.1,map_one]

/-- Products across pairwise disjoint sets, each with a factor that
cannot be scaled to a real vector. No primality is required here. -/
def Blocks (x : Bits I) (f : Poly (Sites I)) (n : ℕ) :=
  ∃ U : Fin n → Finset (Sites I), (∀ i j, i ≠ j → Disjoint (U i) (U j)) ∧
    ∀ i, NonrealBlock x (U i) f

theorem Split.blocks (r : Split (pt x) f n) (t : Thin f) : Blocks x f n := by
  obtain ⟨p,h,d⟩ := r.primes t
  refine ⟨fun i => (p i).vars,d,fun i => ?_⟩
  obtain ⟨bp,ne,dv⟩ := (h i).1
  obtain ⟨u,k⟩ := slice_divisor t r.base bp dv
  exact ⟨u,by rw [k];exact ne⟩

theorem Split.bound_blocks (r : Split (pt x) f n) (t : Thin f) (h : Blocks x f m) :
    m ≤ n := by
  obtain ⟨U,d,k⟩ := h
  choose p e using fun i => (block_iff t r.base (k i).1).mp (k i)
  obtain ⟨s,w,hs⟩ := r.covers
  have inj : Function.Injective p := by
    intro i j hij
    by_contra ne
    obtain ⟨y,hy⟩ := (e i).1.uses t r.base
    exact disjoint_left.mp (d i j ne) ((e i).2.2 hy)
      ((e j).2.2 (by rw [←hij];exact hy))
  have sub : univ.image p ⊆ s := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact hs _ (e i).1 (e i).2.1
  simpa only [card_image_of_injective _ inj,card_univ,Fintype.card_fin] using
    (card_le_card sub).trans w

theorem intrinsic (t : Thin f) (b : Based (pt x) f) :
    Split (pt x) f n ↔ Blocks x f n ∧ ∀ m, Blocks x f m → m ≤ n := by
  refine ⟨fun r => ⟨r.blocks t,fun _ => r.bound_blocks t⟩,?_⟩
  rintro ⟨h,k⟩
  obtain ⟨m,r⟩ := split_exists b
  rwa [le_antisymm (r.bound_blocks t h) (k _ (r.blocks t))]

assert_kernel_only intrinsic
end
end TetraStereo.Clar
