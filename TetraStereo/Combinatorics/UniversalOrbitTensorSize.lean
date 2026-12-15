import TetraStereo.Combinatorics.UniversalOrbitRecords
import TetraStereo.Combinatorics.UniversalChoiceFlex
import TetraStereo.Combinatorics.UniversalChoiceRelabelCard

/-!
# Exact cardinality of a real formula domain

Take one algebraic representative per path component, then ask a
single satisfiability question after removing those representatives.
If a point remains, some component contains two distinct points and
one coordinate sweeps a nondegenerate interval. Otherwise the records
enumerate the whole domain, with a unique record for every point.
No boundedness or closedness hypothesis is required.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut

open Cardinal Set

variable {α : Type}

def residual (f : Formula α) (rs : List (Record α)) :=
  f.and (Formula.any rs bindings).not

theorem residual_iff (f : Formula α) (rs : List (Record α)) (x : α → ℝ) :
    (residual f rs).Holds x ↔ f.Holds x ∧ ¬ ∃ r ∈ rs, States r x := by
  simp only [residual,Formula.Holds,Formula.holds_any,bindings_iff]

variable [DecidableEq α]

def size (xs : List α) (f : Formula α) : Option ℕ :=
  let rs := census xs f
  if decideSat xs (residual f rs) then none else some rs.length

variable {xs : List α} (full : ∀ i, i ∈ xs) {f : Formula α} {n : ℕ}
include full

theorem finite_iff :
    size xs f = some n ↔ (census xs f).length = n ∧
      ∀ y, f.Holds y → ∃ r ∈ census xs f, States r y := by
  have miss : decideSat xs (residual f (census xs f)) = true ↔
      ∃ y, f.Holds y ∧ ¬ ∃ r ∈ census xs f, States r y := by
    simp only [decideSat_iff _ _ full,Formula.Sat,residual_iff]
  unfold size
  dsimp only
  split
  · rename_i hit
    obtain ⟨y,hy,no⟩ := miss.mp hit
    exact ⟨(fun h => nomatch h),fun h => (no (h.2 y hy)).elim⟩
  rename_i rest
  rw [Option.some.injEq]
  refine and_iff_left ?_ |>.symm
  intro y hy
  exact of_not_not fun h => rest (miss.mpr ⟨y,hy,h⟩)

theorem finite_cover (h : size xs f = some n) (y : α → ℝ) (hy : f.Holds y) :
    ∃ r ∈ census xs f, States r y :=
  ((finite_iff full).mp h).2 y hy

theorem finite_algebraic (h : size xs f = some n) (y : α → ℝ) (hy : f.Holds y)
    (i : α) : IsAlgebraic ℚ (y i) := by
  obtain ⟨r,hr,hry⟩ := finite_cover full h y hy
  have tags := ((verify_iff full _ _).mp (census_sound full hr)).1
  exact hry.algebraic (by rwa [tags]) i

variable [Fintype α]

private theorem pinned_block {r : Record α} {y : α → ℝ} (hr : r ∈ census xs f)
    (hy : States r y) : (block xs f r).Holds y := by
  have ok := census_sound full hr
  have hf := (verified full ok).2 y hy
  exact (block_iff full ((verify_iff full _ _).mp ok).1 hy hf y).mpr (JoinedIn.refl hf)

theorem finite_partition (h : size xs f = some n) (y : α → ℝ) :
    f.Holds y ↔ ∃! r, r ∈ census xs f ∧ States r y := by
  constructor
  · intro hy
    obtain ⟨r,hr,hry⟩ := finite_cover full h y hy
    refine ⟨r,⟨hr,hry⟩,?_⟩
    rintro s ⟨hs,hsy⟩
    exact ((census_partition full f y).mp hy).unique
      ⟨hs,pinned_block full hs hsy⟩ ⟨hr,pinned_block full hr hry⟩
  rintro ⟨r,⟨hr,hry⟩,_⟩
  exact (verified full (census_sound full hr)).2 y hry

theorem finite_size (h : size xs f = some n) : #(domain f) = (n : Cardinal) := by
  classical
  let L := (census xs f).toFinset
  have mem (r : L) : r.val ∈ census xs f := List.mem_toFinset.mp r.property
  have ok (r : L) := point_spec full (census_sound full (mem r))
  let Q : L → domain f := fun r => ⟨point r.val,(ok r).2⟩
  have bij : Function.Bijective Q := by
    constructor
    · intro r s e
      have same : States s.val (point r.val) := by
        rw [show point r.val = point s.val from congrArg Subtype.val e]
        exact (ok s).1
      exact Subtype.ext (((finite_partition full h _).mp (ok r).2).unique
        ⟨mem r,(ok r).1⟩ ⟨mem s,same⟩)
    rintro ⟨y,hy⟩
    obtain ⟨r,hr,hry⟩ := finite_cover full h y hy
    exact ⟨⟨r,List.mem_toFinset.mpr hr⟩,
      Subtype.ext (point_unique full (census_sound full hr) hry).symm⟩
  rw [← Cardinal.mk_congr (Equiv.ofBijective Q bij),Cardinal.mk_fintype,Fintype.card_coe]
  exact congrArg Nat.cast ((List.toFinset_card_of_nodup (census_nodup full f)).trans
    ((finite_iff full).mp h).1)

theorem continuum_size (h : size xs f = none) : #(domain f) = 𝔠 := by
  unfold size at h
  dsimp only at h
  split at h
  · rename_i hit
    obtain ⟨y,hy⟩ := (decideSat_iff _ _ full).mp hit
    obtain ⟨hf,no⟩ := (residual_iff _ _ _).mp hy
    obtain ⟨r,hr,b⟩ := census_covers full hf
    obtain ⟨tags,x,hx,hfx⟩ := (verify_iff full _ _).mp (census_sound full hr)
    have path := (block_iff full tags hx hfx y).mp b
    have diff : ∃ i, x i ≠ y i := by
      by_contra! eq
      exact no ⟨r,hr,funext eq ▸ hx⟩
    obtain ⟨i,ne⟩ := diff
    rw [← image_id (domain f)]
    apply le_antisymm (coordinate_bound id _)
    apply sweep_lower id id (fun _ _ _ _ e => congrArg range e) ne
    intro t ht
    obtain ⟨z,p,e⟩ := sweep path (.var i) ht
    exact ⟨z,p.target_mem,i,e⟩
  contradiction

theorem size_spec (f : Formula α) :
    #(domain f) = match size xs f with
      | some n => (n : Cardinal)
      | none => 𝔠 := by
  cases e : size xs f with
  | some n => exact finite_size full e
  | none => exact continuum_size full e

assert_kernel_only residual_iff
assert_kernel_only finite_iff
assert_kernel_only finite_cover
assert_kernel_only finite_algebraic
assert_kernel_only finite_partition
assert_kernel_only finite_size
assert_kernel_only continuum_size
assert_kernel_only size_spec

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut
