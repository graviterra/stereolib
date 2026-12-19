import TetraStereo.Combinatorics.UniversalRingNetworkEightGroup
import TetraStereo.Combinatorics.UniversalRingNetworkEightLock
import TetraStereo.Combinatorics.UniversalRingNetworkDecide

/-! # Ordinary readings cannot distinguish the two markings -/

namespace TetraStereo.Combinatorics.RingBoundary.Network.Eight
open HexagonStrip Filter Topology Set
open Universal.Choice.Orbit Equiv Recover Flex

open Site
variable {E : Table Site} {X : Set (Table Site)}

private theorem twin {I : Type} [DecidableEq I] {q : I → V} (x y : I)
    (h : ∀ i, i ≠ x → i ≠ y → table q (x,i) = table q (y,i)) :
    Preserved (table q) (Equiv.swap x y) := by
  have rev (i j : I) : table q (i,j) = table q (j,i) := by
    simp only [table,norm_sub_rev (q i) (q j)]
  have row (i : I) (ix : i ≠ x) (iy : i ≠ y) :
      table q (i,x) = table q (i,y) := (rev i x).trans ((h i ix iy).trans (rev y i))
  intro i j
  by_cases ix : i = x
  · subst i
    rw [swap_apply_left]
    by_cases jx : j = x
    · subst j; simp [table]
    by_cases jy : j = y
    · subst j; rw [swap_apply_right,rev]
    rw [swap_apply_of_ne_of_ne jx jy,h j jx jy]
  by_cases iy : i = y
  · subst i
    rw [swap_apply_right]
    by_cases jx : j = x
    · subst j; rw [swap_apply_left,rev]
    by_cases jy : j = y
    · subst j; simp [table]
    rw [swap_apply_of_ne_of_ne jx jy,h j jx jy]
  rw [swap_apply_of_ne_of_ne ix iy]
  by_cases jx : j = x
  · subst j; rw [swap_apply_left,row i ix iy]
  by_cases jy : j = y
  · subst j; rw [swap_apply_right,row i ix iy]
  rw [swap_apply_of_ne_of_ne jx jy]

theorem unavoidable (e : E ∈ family Bond (table base)) : A ∈ mask E ∨ B ∈ mask E := by
  obtain ⟨_,⟨q,inj,rfl⟩,h⟩ := e
  have len (i j : Site) (b : Bond i j) : table q (i,j) = sq i j :=
    (h i j b).trans (base_sq i j)
  have rev (i j : Site) : table q (i,j) = table q (j,i) := by
    simp only [table,norm_sub_rev (q i) (q j)]
  rcases fork_lock h inj with hu|hv
  · left
    apply twin
    intro i ia ib
    cases i
    · exact (ia rfl).elim
    · exact (ib rfl).elim
    · rw [len a c rfl,len b c rfl]; rfl
    · rw [len a d rfl,len b d rfl]; rfl
    · exact (rev a u).trans (hu.trans (rev u b))
    · rw [len a v rfl,len b v rfl]; rfl
    · rw [len a r rfl,len b r rfl]; rfl
    rw [len a s rfl,len b s rfl]; rfl
  right
  apply twin
  intro i ic id
  cases i
  · rw [len c a rfl,len d a rfl]; rfl
  · rw [len c b rfl,len d b rfl]; rfl
  · exact (ic rfl).elim
  · exact (id rfl).elim
  · rw [len c u rfl,len d u rfl]; rfl
  · exact (rev c v).trans (hv.trans (rev v d))
  · rw [len c r rfl,len d r rfl]; rfl
  rw [len c s rfl,len d s rfl]; rfl

private theorem shadow (e : E ∈ family Bond (table base)) {g : Perm Site}
    (h : g ∈ stabilizer (ink false) (table base)) :
    ∃ k ∈ stabilizer (ink true) (table base), relabel g E = relabel k E := by
  have id : (1 : Perm Site) ∈ stabilizer (ink true) (table base) := Subgroup.one_mem _
  have both := (coloured AB).mpr (Or.inr rfl)
  have x : A * AB⁻¹ = B := by ext i; cases i <;> rfl
  have y : B * AB⁻¹ = A := by ext i; cases i <;> rfl
  rcases (plain g).mp h with rfl|rfl|rfl|rfl
  · exact ⟨1,id,rfl⟩
  · rcases unavoidable e with l|r
    · exact ⟨1,id,(relabel_iff _ _).mpr l⟩
    exact ⟨AB,both,match_iff.mpr (x.symm ▸ r)⟩
  · rcases unavoidable e with l|r
    · exact ⟨AB,both,match_iff.mpr (y.symm ▸ l)⟩
    exact ⟨1,id,(relabel_iff _ _).mpr r⟩
  exact ⟨AB,both,rfl⟩

theorem indistinguishable (sub : X ⊆ family Bond (table base)) :
    concordant X (orbit (ink false)) (orbit (ink true)) := by
  intro E e F f
  rw [orbit_faithful,orbit_faithful]
  have lift {m : Marking Site} {g : Perm Site} (h : Allowed m g) (eq : relabel g E = F) :
      g ∈ stabilizer m (table base) :=
    ⟨h,(reflects (sub e).1 g).mp (eq.symm ▸ (sub f).1)⟩
  constructor
  · rintro ⟨g,h,eq⟩
    obtain ⟨k,hk,t⟩ := shadow (sub e) (lift h eq)
    exact ⟨k,hk.1,t.symm.trans eq⟩
  rintro ⟨g,h,eq⟩
  exact ⟨g,((plain g).mpr (four (lift h eq).2)).1,eq⟩

theorem different : stabilizer (ink false) (table base) ≠ stabilizer (ink true) (table base) := by
  intro h
  have z := (plain A).mpr (.inr (.inl rfl))
  rw [h,coloured] at z
  rcases z with e|e
  · exact absurd (Equiv.congr_fun e a) (by decide)
  exact absurd (Equiv.congr_fun e c) (by decide)

theorem ordinary_fails (sub : X ⊆ family Bond (table base)) :
    ¬ OrdinaryIdentifies Bond base X :=
  fun t => different (t _ _ (ink_marks false) (ink_marks true) (indistinguishable sub))

assert_kernel_only unavoidable
assert_kernel_only indistinguishable
assert_kernel_only different
assert_kernel_only ordinary_fails

end TetraStereo.Combinatorics.RingBoundary.Network.Eight
