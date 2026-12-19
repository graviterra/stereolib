import TetraStereo.Combinatorics.UniversalRingFlexPrepare
import TetraStereo.Combinatorics.UniversalRingReconstructionTags

/-! # Distinctive nonbond distances with every ring edge locked -/
namespace TetraStereo.Combinatorics.RingBoundary.Flex
open HexagonStrip Filter Topology Set
open scoped InnerProductSpace
noncomputable section
open Recover
variable {I : Type} {bond : I → I → Prop} {p q : I → V}

/-- Change a specified chord by moving only its first endpoint. -/
theorem Link.vary (L : Link bond) (h : Locked bond p q) (good : General q)
    {i j : I} (ij : i ≠ j) (unlocked : ¬bond i j) :
    ∃ᶠ r in 𝓝 q, Locked bond p r ∧ (∀ k, k ≠ i → r k = q k) ∧
      table r (i,j) ≠ table q (i,j) := by
  obtain ⟨a,b,ia,ib,ab,t⟩ := L.two i
  have ja : j ≠ a := fun e => unlocked ((t j).mpr (.inl e))
  have jb : j ≠ b := fun e => unlocked ((t j).mpr (.inr e))
  have works := (repair_chord (good i a b ia ib ab) (good j a b ja jb ab)).mono
    (q := fun x => (∀ l, bond i l → ‖x-q l‖^2 = ‖q i-q l‖^2) ∧ ‖x-q j‖^2 ≠ ‖q i-q j‖^2)
    (by
      rintro x ⟨u,v,w⟩
      refine ⟨fun l bl => ?_,w⟩
      rcases (t l).mp bl with rfl|rfl
      · exact u
      · exact v)
  apply (L.displace h _ works).mono
  rintro r ⟨z,f,m⟩
  exact ⟨z,f,by simpa only [table,f j ij.symm] using m⟩

def distinct (bond : I → I → Prop) (p : I → V) (t : I × I × I × I) :=
  t.1 ≠ t.2.1 → ¬bond t.1 t.2.1 → t.2.2.1 ≠ t.1 → t.2.2.2 ≠ t.1 →
    table p (t.1,t.2.1) ≠ table p t.2.2

theorem keep_distinct [Fintype I] (bond : I → I → Prop) (q : I → V) :
    ∀ᶠ r in 𝓝 q, ∀ t, distinct bond q t → distinct bond r t := by
  simp only [eventually_all,distinct]
  rintro ⟨i,j,k,l⟩ h ij b ki li
  exact (isClosed_eq ((continuous_apply (i,j)).comp continuous_table)
    ((continuous_apply (k,l)).comp continuous_table)).isOpen_compl.mem_nhds (h ij b ki li)

theorem Link.separate [Fintype I] (L : Link bond)
    (hp : Function.Injective p) (seed : ∃ i, Bent bond p i)
    {U : Set (I → V)} (hu : IsOpen U) (u : p ∈ U) :
    ∃ q ∈ U, Locked bond p q ∧ Function.Injective q ∧ General q ∧ ∀ t, distinct bond q t := by
  let valid (q : I → V) := q ∈ U ∧ Locked bond p q ∧ Function.Injective q ∧ General q
  have init : ∃ q, valid q := L.prepare hp seed hu u
  obtain ⟨q,⟨uq,h,inj,g⟩,d⟩ := fulfill valid (distinct bond) init (by
    rintro q ⟨inside,locked,inj,gen⟩ ⟨i,j,k,l⟩ bad
    change ¬ (i ≠ j → ¬ bond i j → k ≠ i → l ≠ i →
      table q (i,j) ≠ table q (k,l)) at bad
    simp only [Classical.not_imp,not_not] at bad
    obtain ⟨ij,b,ki,li,tie⟩ := bad
    have near : ∀ᶠ r in 𝓝 q, r ∈ U := hu.mem_nhds inside
    obtain ⟨r,⟨len,f,m⟩,ru,ri,keep,old⟩ := ((L.vary locked gen ij b).and_eventually
      (near.and ((keep_injective inj).and
        ((keep_triangles q).and (keep_distinct bond q))))).exists
    refine ⟨r,⟨ru,len,ri,fun a c d ac ad cd => keep _ _ _ (gen a c d ac ad cd)⟩,old,?_⟩
    intro _ _ _ _
    change table r (i,j) ≠ table r (k,l)
    have unchanged : table r (k,l) = table q (k,l) := by simp [table,f k ki,f l li]
    rwa [unchanged,← tie])
  exact ⟨q,uq,h,inj,g,d⟩

theorem Link.tags (L : Link bond) (rich : Rich bond) (clean : ∀ t, distinct bond p t) :
    Function.Injective (tag (table p)) := by
  intro i k eq
  by_contra ik
  obtain ⟨j,ij,kj,b⟩ : ∃ j, i ≠ j ∧ k ≠ j ∧ ¬ bond i j := by
    obtain ⟨a,c,ai,ci,ac,ba,bc⟩ := rich i
    by_cases h : k = a
    · exact ⟨c,ci.symm,h.symm ▸ ac,bc⟩
    exact ⟨a,ai.symm,h,ba⟩
  have mem : table p (i,j) ∈ tag (table p) k := by rw [← eq]; exact ⟨j,rfl⟩
  obtain ⟨l,e⟩ := mem
  change table p (k,l) = table p (i,j) at e
  by_cases li : l = i
  · subst l
    have rev : table p (j,i) = table p (i,j) := by simp only [table,norm_sub_rev (p j) (p i)]
    exact clean (j,i,k,i) ij.symm (fun t => b (L.symm t)) kj ij (rev.trans e.symm)
  exact clean (i,j,k,l) ij b (Ne.symm ik) li e.symm

assert_kernel_only Link.vary
assert_kernel_only keep_distinct
assert_kernel_only Link.separate
assert_kernel_only Link.tags

end
end TetraStereo.Combinatorics.RingBoundary.Flex
