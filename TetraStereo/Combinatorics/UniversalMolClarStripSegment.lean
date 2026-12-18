import TetraStereo.Combinatorics.UniversalMolClarStripEquality

/-! # Filling in the straight chain of cells

Extremes of any transverse coordinate occur on the boundary.
A connected set of cells cannot skip a longitudinal coordinate.
Thus the entire region is exactly an interval of consecutive
cells on one of the three lattice axes.
-/
namespace TetraStereo.Clar.Hex.Strip
open Finset Equiv Dual
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {P Q : Perm I}
  {a : Chart E} {B : Finset Point} {S : Finset (Face B)}

/-- A straight chain consisting of one or more cells. -/
structure Segment (S : Finset (Face B)) : Prop where
  out : none ∉ S
  shape : ∃ (d : Direction) (p : Point) (n : ℕ),
    S.image pos = (range (n + 1)).image (fun k : ℕ => along d p (k : ℤ))

theorem Segment.nonempty (line : Segment S) : S.Nonempty := by
  obtain ⟨d,p,n,shape⟩ := line.shape
  have h : p ∈ S.image pos := by rw [shape];exact mem_image.mpr ⟨0,by simp,by simp⟩
  obtain ⟨f,hf,_⟩ := mem_image.mp h
  exact ⟨f,hf⟩

theorem Segment.no_core (line : Segment S) (a : Chart E) : core a S = ∅ := by
  obtain ⟨d,p,n,shape⟩ := line.shape
  have flat (r) (h : face B r ∈ S) : across d r = across d p := by
    have m := projected line.out h
    rw [shape] at m
    obtain ⟨k,_,rfl⟩ := mem_image.mp m
    exact parallel _ _ _
  apply eq_empty_of_forall_notMem
  intro r hr
  obtain ⟨x,y,z⟩ := (mem_core _).mp hr
  have u := flat _ x
  have v := flat _ y
  have w := flat _ z
  cases d <;> simp only [across,west,south] at * <;> omega

variable (H : Region a P Q S) (G : Solid a B)
include H G

theorem Region.rim {f} (m : f ∈ S) {p : Point} (h : Arrow (pos f) p)
    (n : face B p ∉ S) : Border (net a B) S f := by
  obtain ⟨e,r,s⟩ := h.edge G H.out m
  exact ⟨e,.inl ⟨⟨r.symm ▸ m,by rw [s];exact n⟩,r⟩⟩

theorem Region.flat {d} (bound : ∀ f g, Border (net a B) S f → Border (net a B) S g →
    across d (pos f) = across d (pos g)) :
    ∀ f ∈ S, ∀ g ∈ S, across d (pos f) = across d (pos g) := by
  obtain ⟨l,hl,lo⟩ := S.exists_min_image (fun f => across d (pos f)) H.nonempty
  obtain ⟨r,hr,hi⟩ := S.exists_max_image (fun f => across d (pos f)) H.nonempty
  obtain ⟨p,hp,u⟩ := skew' d (pos l)
  obtain ⟨q,hq,v⟩ := skew d (pos r)
  have a : face B p ∉ S := fun m => by
    have z := lo _ m
    rw [at_pos H.out m] at z
    exact (not_lt_of_ge z) u
  have b : face B q ∉ S := fun m => by
    have z := hi _ m
    rw [at_pos H.out m] at z
    exact (not_lt_of_ge z) v
  have e := bound l r (H.rim G hl hp a) (H.rim G hr hq b)
  intro f hf g hg
  exact le_antisymm ((hi f hf).trans (e.ge.trans (lo g hg)))
    ((hi g hg).trans (e.ge.trans (lo f hf)))

theorem Region.between (d : Direction) {f g : Face B} (hf : f ∈ S) (hg : g ∈ S) (z : ℤ)
    (low : lengthwise d (pos f) ≤ z) (high : z ≤ lengthwise d (pos g)) :
    ∃ x ∈ S, lengthwise d (pos x) = z := by
  by_contra! bad
  let before (t : Face B) := lengthwise d (pos t) < z
  have keep (e : Edge E) (p : PairIn (net a B) S e) :
      before ((net a B).s e) = before ((net a B).t e) := by
    obtain ⟨l,h,_⟩ := step_length d (Arrow.of_edge H.out p)
    have b := bad _ p.1
    have c := bad _ p.2
    apply propext
    unfold before
    omega
  have eq := H.connected G before keep hf hg
  have bg : before g := eq.mp (lt_of_le_of_ne low (bad f hf))
  exact (not_lt_of_ge high) bg

theorem Region.segment {d} (bound : ∀ f g, Border (net a B) S f → Border (net a B) S g →
    across d (pos f) = across d (pos g)) : Segment S := by
  obtain ⟨f,hf,lo⟩ := S.exists_min_image (fun t => lengthwise d (pos t)) H.nonempty
  obtain ⟨g,hg,hi⟩ := S.exists_max_image (fun t => lengthwise d (pos t)) H.nonempty
  let n := (lengthwise d (pos g) - lengthwise d (pos f)).toNat
  refine ⟨H.out,d,pos f,n,?_⟩
  ext p
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    have l := lo x hx
    have m := hi x hx
    let k := lengthwise d (pos x) - lengthwise d (pos f)
    refine mem_image.mpr ⟨k.toNat,mem_range.mpr (by unfold n k;omega),?_⟩
    rw [Int.toNat_of_nonneg (show 0 ≤ k by unfold k;omega)]
    exact (recover (H.flat G bound x hx f hf)).symm
  intro h
  obtain ⟨k,hk,rfl⟩ := mem_image.mp h
  rw [mem_range] at hk
  have t := lo g hg
  obtain ⟨x,hx,eq⟩ := H.between G d hf hg (lengthwise d (pos f) + k)
    (by omega) (by unfold n at hk;omega)
  refine mem_image.mpr ⟨x,hx,?_⟩
  have e := recover (H.flat G bound x hx f hf)
  rwa [eq,add_sub_cancel_left] at e

omit H G
variable {K : Type*} [Fintype K] {q : K → Perm I} {U : K → Finset (Face B)}
  {m : Edge E → ℕ}

theorem Family.segment (W : Family a P q U) (G : Solid a B) (M : Optimal a B P K m)
    (i : K) : Segment (U i) := by
  obtain ⟨_,h⟩ := W.collinear G M i
  exact (W.reg i).segment G h

assert_kernel_only Segment.no_core
assert_kernel_only Family.segment
end
end TetraStereo.Clar.Hex.Strip
