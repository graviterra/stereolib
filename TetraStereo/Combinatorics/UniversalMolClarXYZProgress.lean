import TetraStereo.Combinatorics.UniversalMolClarXYZDepth

/-! # Quantitative splitting of an arbitrary family of ordered matching pairs -/
namespace TetraStereo.Clar.XYZ
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {c : Chart E} {S : Finset (Pair E)}
  {v u a b : I} {y z : Bits I} {A : Pair E → ℂ} {ε : ℝ}
variable {d : Pair E}

theorem step (big : 1 < S.card) (r : Within c S A ε) (hd : d ∈ S) :
    ∃ T : Finset (Pair E), d ∈ T ∧ depth c T < depth c S ∧ Within c T A (2*ε) := by
  by_cases g : Covered c S
  case neg =>
    unfold Covered at g
    push Not at g
    obtain ⟨v,b,last,h,k,f,hf,p⟩ := g
    have bound := empty_bound r last h hf p
    by_cases e : Empty d v b
    · refine ⟨S.filter (fun q => Empty q v b),mem_filter.mpr ⟨hd,e⟩,
        freeze (filter_subset _ _) h k (n := 0) ?_,fun z => ?_⟩
      · intro q hq
        obtain ⟨n,m⟩ := (mem_filter.mp hq).2
        simp [combined,mult,Ne.symm n,Ne.symm m]
      exact (bound z).trans (by linarith [(norm_nonneg _).trans (r z)])
    refine ⟨S.filter (fun q => ¬Empty q v b),mem_filter.mpr ⟨hd,e⟩,
      fill (filter_subset _ _) h k hf p (fun _ l => (mem_filter.mp l).2),fun z => ?_⟩
    apply half _ (bound z)
    rw [total,contribution,add_comm,sum_filter_add_sum_filter_not]
    exact r z
  obtain ⟨v,u,a,b,k⟩ := top c big
  by_cases e : Full d v b
  · refine ⟨S.filter (fun q => Full q v b),mem_filter.mpr ⟨hd,e⟩,
      freeze (filter_subset _ _) k.high k.varies (n := 3) ?_,fun z => (k.bounded g r z).1⟩
    intro q hq
    obtain ⟨n,m⟩ := (mem_filter.mp hq).2
    simp [combined,mult,n,m]
  have n := g _ _ k.last k.high k.varies d hd
  have t : ∃ s, Single s d v b := by
    by_cases m : d.1.val v = b
    · exact ⟨false,m,fun l => e ⟨m,l⟩⟩
    exact ⟨true,by_contra fun l => n ⟨m,l⟩,m⟩
  obtain ⟨s,hs⟩ := t
  refine ⟨S.filter (fun q => Single s q v b),mem_filter.mpr ⟨hd,hs⟩,
    freeze (filter_subset _ _) k.high k.varies (n := if s then 2 else 1) ?_,
    fun z => (k.bounded g r z).2 s⟩
  intro q hq
  obtain ⟨m,l⟩ := (mem_filter.mp hq).2
  cases s <;> simp [layer] at m l <;> simp [combined,mult,m,Ne.symm l]

assert_kernel_only step
end
end TetraStereo.Clar.XYZ
