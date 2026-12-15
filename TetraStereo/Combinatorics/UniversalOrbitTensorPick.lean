import TetraStereo.Combinatorics.UniversalEnergyTameRoots
import TetraStereo.Combinatorics.UniversalCellThresholdBase

/-!
# A first-order choice determined by the one-dimensional set itself

Prefer nonnegative points when available, otherwise reflect the set.
Use the least admissible point when it exists. At a missing lower endpoint
use the midpoint of the first open interval, truncated at length one.
Every test in the definition uses real order and arithmetic. Finite
frontier guarantees existence and is unnecessary for uniqueness or
membership. Arbitrary real values of the other coordinates are allowed.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut
open Set Cell

def half (s : Set ℝ) := {u : ℝ | 0 ≤ u ∧ u ∈ s}
def reflected (s : Set ℝ) := {u : ℝ | -u ∈ s}

def reach (s : Set ℝ) (a : ℝ) :=
  {u : ℝ | u ≤ a+1 ∧ ∀ v : ℝ, a < v → v < u → v ∈ s}

def First (s : Set ℝ) (t : ℝ) : Prop :=
  ∃ a : ℝ, IsGLB (half s) a ∧
    ((a ∈ s ∧ t = a) ∨ (a ∉ s ∧ ∃ b : ℝ, IsLUB (reach s a) b ∧ a < b ∧ t = (a+b)/2))

def Pick (s : Set ℝ) (t : ℝ) : Prop :=
  ((half s).Nonempty ∧ First s t) ∨ (¬(half s).Nonempty ∧ First (reflected s) (-t))

variable {s : Set ℝ} {a t u : ℝ}

theorem First.mem (h : First s t) : t ∈ s := by
  obtain ⟨a,_,⟨ha,rfl⟩|⟨_,b,hb,lt,rfl⟩⟩ := h
  · exact ha
  obtain ⟨v,hv,hi,_⟩ := hb.exists_between (by linarith only [lt] : (a+b)/2 < b)
  exact hv.2 _ (by linarith only [lt]) hi

theorem First.unique (ht : First s t) (hu : First s u) : t = u := by
  obtain ⟨x,hx,l⟩ := ht
  obtain ⟨y,hy,r⟩ := hu
  obtain rfl := hx.unique hy
  rcases l with ⟨m,rfl⟩|⟨m,b,hb,_,rfl⟩ <;> rcases r with ⟨n,rfl⟩|⟨n,c,hc,_,rfl⟩
  · rfl
  · contradiction
  · contradiction
  rw [hb.unique hc]

theorem pick_mem (h : Pick s t) : t ∈ s := by
  rcases h with ⟨_,p⟩|⟨_,p⟩
  · exact p.mem
  simpa only [reflected,mem_setOf_eq,neg_neg] using p.mem

theorem pick_unique (ht : Pick s t) (hu : Pick s u) : t = u := by
  rcases ht with ⟨h,p⟩|⟨h,p⟩ <;> rcases hu with ⟨g,q⟩|⟨g,q⟩
  · exact p.unique q
  · contradiction
  · contradiction
  exact neg_injective (p.unique q)

private theorem interval (finite : (frontier s).Finite) (glb : IsGLB (half s) a)
    (na : a ∉ s) : ∃ u ∈ reach s a, a < u := by
  have closed : IsClosed (frontier s \ {a}) := finite.diff.isClosed
  obtain ⟨l,r,⟨lo,hi⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (closed.isOpen_compl.mem_nhds (show a ∈ (frontier s \ {a})ᶜ by simp))
  let b := min r (a+1)
  have lt : a < b := lt_min hi (lt_add_one a)
  have cover : Ioo a b ⊆ interior s ∪ interior sᶜ := by
    rw [← compl_frontier_eq_union_interior]
    intro x hx hf
    exact sub ⟨lo.trans hx.1,hx.2.trans_le (min_le_left _ _)⟩ ⟨hf,hx.1.ne'⟩
  obtain ⟨x,hx,ax,xb⟩ := glb.exists_between' (fun h => na h.2) lt
  refine ⟨b,⟨min_le_right _ _,?_⟩,lt⟩
  intro y ay yb
  by_contra ny
  have xi : x ∈ interior s :=
    (cover ⟨ax,xb⟩).resolve_right (fun h => interior_subset h hx.2)
  have yi : y ∈ interior sᶜ :=
    (cover ⟨ay,yb⟩).resolve_left (fun h => ny (interior_subset h))
  obtain ⟨_,_,p,q⟩ := isPreconnected_Ioo _ _ isOpen_interior isOpen_interior cover
    ⟨x,⟨ax,xb⟩,xi⟩ ⟨y,⟨ay,yb⟩,yi⟩
  exact interior_subset q (interior_subset p)

theorem first_exists (finite : (frontier s).Finite) (h : (half s).Nonempty) :
    ∃ t, First s t := by
  let a := sInf (half s)
  have glb : IsGLB (half s) a := isGLB_csInf h ⟨0,fun _ x => x.1⟩
  by_cases mem : a ∈ s
  · exact ⟨a,a,glb,.inl ⟨mem,rfl⟩⟩
  obtain ⟨u,hu,lt⟩ := interval finite glb mem
  have lub : IsLUB (reach s a) (sSup (reach s a)) :=
    isLUB_csSup ⟨u,hu⟩ ⟨a+1,fun _ x => x.1⟩
  exact ⟨_,a,glb,.inr ⟨mem,_,lub,lt.trans_le (lub.1 hu),rfl⟩⟩

theorem pick_finite (finite : (frontier s).Finite) (h : s.Nonempty) :
    ∃! t, Pick s t := by
  suffices ex : ∃ t, Pick s t by
    obtain ⟨v,p⟩ := ex
    exact ⟨v,p,fun _ q => pick_unique q p⟩
  by_cases ne : (half s).Nonempty
  · obtain ⟨t,p⟩ := first_exists finite ne
    exact ⟨t,.inl ⟨ne,p⟩⟩
  obtain ⟨x,hx⟩ := h
  have n : x < 0 := lt_of_not_ge fun ge => ne ⟨x,ge,hx⟩
  have good : (frontier (reflected s)).Finite := by
    have f : (Neg.neg ⁻¹' frontier s).Finite := finite.preimage (fun _ _ _ _ e => neg_injective e)
    exact f.subset (continuous_neg.frontier_preimage_subset s)
  obtain ⟨t,p⟩ := first_exists good ⟨-x,neg_nonneg.mpr n.le,by
    simpa only [reflected,mem_setOf_eq,neg_neg] using hx⟩
  exact ⟨-t,.inr ⟨ne,by rwa [neg_neg]⟩⟩

variable {α : Type} [DecidableEq α] (i : α) (ρ : α → ℝ) (f : Formula α)

theorem fibre_frontier :
    (frontier {x | f.Holds (Function.update ρ i x)}).Finite := by
  let S := {x | f.Holds (Function.update ρ i x)}
  refine (Energy.cuts i ρ f).toFinset.finite_toSet.subset ?_
  intro x hx
  rw [Finset.mem_coe,Multiset.mem_toFinset]
  by_contra n
  have h := Energy.stable_off_cuts i ρ f x n
  by_cases p : x ∈ S
  · exact hx.2 (mem_interior_iff_mem_nhds.mpr (h.mono fun _ e => e.mpr p))
  have hc : x ∈ frontier Sᶜ := by rw [frontier_compl]; exact hx
  exact hc.2 (mem_interior_iff_mem_nhds.mpr (h.mono fun _ e => mt e.mp p))

theorem pick_fibre (h : {x | f.Holds (Function.update ρ i x)}.Nonempty) :
    ∃! t, Pick {x | f.Holds (Function.update ρ i x)} t :=
  pick_finite (fibre_frontier i ρ f) h

theorem pick_spec (g : Formula Unit) (h : (ray g).Nonempty) : ∃! t, Pick (ray g) t := by
  apply pick_finite _ h
  have eq (x : ℝ) : Function.update (fun _ : Unit => (0:ℝ)) () x = fun _ => x := by
    funext i
    cases i
    simp
  simpa only [eq,ray] using fibre_frontier () (fun _ => 0) g

assert_kernel_only First.mem
assert_kernel_only First.unique
assert_kernel_only pick_mem
assert_kernel_only pick_unique
assert_kernel_only first_exists
assert_kernel_only pick_finite
assert_kernel_only fibre_frontier
assert_kernel_only pick_fibre
assert_kernel_only pick_spec
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut
