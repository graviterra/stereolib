import TetraStereo.Combinatorics.UniversalRingFlexMotion

/-! # Exact-length preparation from one initial bend -/
namespace TetraStereo.Combinatorics.RingBoundary.Flex
open HexagonStrip Filter Topology Set
open scoped InnerProductSpace
noncomputable section

variable {I : Type} {bond : I → I → Prop} {p : I → V}

theorem Link.prepare [Fintype I] (L : Link bond)
    (hp : Function.Injective p) (seed : ∃ i, Bent bond p i)
    {U : Set (I → V)} (hu : IsOpen U) (u : p ∈ U) :
    ∃ q ∈ U, Locked bond p q ∧ Function.Injective q ∧ General q := by
  let valid (q : I → V) := q ∈ U ∧ Locked bond p q ∧ Function.Injective q ∧ ∃ i, Bent bond q i
  have start : valid p := ⟨u,fun _ _ _ => rfl,hp,seed⟩
  have aux : ∃ q, valid q ∧ General q := by
    refine spread valid (fun q i j k => Triangle (q i) (q j) (q k))
      (Bent bond) bond ⟨p,start⟩ (fun _ h => h.2.2.2) L.connected ?_ ?_
    · intro q _ i j _ e h
      obtain ⟨a,b,ja,jb,ab,t⟩ := L.two j
      exact ⟨a,b,t,h j a b ja jb ab (.inr ((t i).mp (L.symm e)))⟩
    intro q v i bend a b c ab ac bc where_i bad
    obtain ⟨inside,locked,inj,beginning⟩ := v
    have f : ∃ᶠ r in 𝓝 q, Locked bond p r ∧ Triangle (r a) (r b) (r c) := by
      rcases where_i with rfl|rfl|rfl
      · exact L.line locked inj bend ab ac bc bad
      · exact (L.line locked inj bend ab.symm bc ac (fun h => bad h.swap)).mono
          fun _ h => ⟨h.1,h.2.swap⟩
      · exact (L.line locked inj bend bc.symm ac.symm ab.symm (fun h => bad h.flip)).mono
          fun _ h => ⟨h.1,h.2.flip⟩
    have near : ∀ᶠ r in 𝓝 q, r ∈ U := hu.mem_nhds inside
    obtain ⟨r,⟨h,t⟩,rU,ri,keep⟩ :=
      (f.and_eventually (near.and ((keep_injective inj).and (keep_triangles q)))).exists
    obtain ⟨k,x,y,e,g⟩ := beginning
    exact ⟨r,⟨rU,h,ri,k,x,y,e,keep k x y g⟩,keep,t⟩
  obtain ⟨q,⟨qu,h,inj,_⟩,gen⟩ := aux
  exact ⟨q,qu,h,inj,gen⟩

assert_kernel_only Link.prepare

end
end TetraStereo.Combinatorics.RingBoundary.Flex
