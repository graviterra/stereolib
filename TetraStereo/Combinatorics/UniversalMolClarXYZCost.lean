import TetraStereo.Combinatorics.UniversalMolClarXYZVacantCost

/-! # A decreasing upper bound with one factor of two per varying north edge -/
namespace TetraStereo.Clar.XYZ
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {c : Chart E} {S : Finset (Pair E)}
  {v u a b : I} {y z : Bits I} {A : Pair E → ℂ} {ε : ℝ}
variable {T : Finset (Pair E)} {d : Pair E}

def cost (c : Chart E) (S : Finset (Pair E)) (A : Pair E → ℂ) :=
  2 ^ (live c S).card * mass (total c S A)

theorem less_cost (h : T ⊆ S) (p : c.L b = north (c.R v)) (k : changes S v b)
    {n : ℕ} (r : ∀ d ∈ T, combined d v b = n)
    (t : mass (total c T A) ≤ 2 * mass (total c S A)) :
    depth c T < depth c S ∧ cost c T A ≤ cost c S A := by
  have sub : live c T ⊂ live c S := by
    refine ⟨live_mono c h,fun g => ?_⟩
    have w : v ∈ live c S := mem_filter.mpr ⟨mem_univ _,b,p,k⟩
    obtain ⟨j,l,t⟩ := (mem_filter.mp (g w)).2
    rw [c.li (l.trans p.symm)] at t
    obtain ⟨d,hd,e,he,n⟩ := t
    exact n ((r _ hd).trans (r _ he).symm)
  refine ⟨freeze h p k r,(mul_le_mul_of_nonneg_left t (by positivity)).trans ?_⟩
  rw [←mul_assoc,←pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
    (show (live c T).card + 1 ≤ (live c S).card from card_lt_card sub)) (positive _)

theorem reduce_cost (big : 1 < S.card) (c : Chart E) (A : Pair E → ℂ) (hd : d ∈ S) :
    ∃ T : Finset (Pair E), d ∈ T ∧ depth c T < depth c S ∧ cost c T A ≤ cost c S A := by
  by_cases g : Covered c S
  case neg =>
    unfold Covered at g
    push Not at g
    obtain ⟨v,b,last,h,k,f,hf,p⟩ := g
    have bound := vacant_cost A last h hf p
    by_cases e : Empty d v b
    · refine ⟨S.filter (fun q => Empty q v b),mem_filter.mpr ⟨hd,e⟩,
        less_cost (filter_subset _ _) h k (n := 0) ?_ bound.1⟩
      · intro q hq
        obtain ⟨n,m⟩ := (mem_filter.mp hq).2
        simp [combined,mult,Ne.symm n,Ne.symm m]
    refine ⟨S.filter (fun q => ¬Empty q v b),mem_filter.mpr ⟨hd,e⟩,
      fill (filter_subset _ _) h k hf p (fun _ l => (mem_filter.mp l).2),?_⟩
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (card_le_card (live_mono c (filter_subset _ _))))
      bound.2 (positive _) (by positivity)
  obtain ⟨v,u,a,b,k⟩ := top c big
  by_cases e : Full d v b
  · refine ⟨S.filter (fun q => Full q v b),mem_filter.mpr ⟨hd,e⟩,
      less_cost (filter_subset _ _) k.high k.varies (n := 3) ?_ (k.mass_bound g A).1⟩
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
    less_cost (filter_subset _ _) k.high k.varies (n := if s then 2 else 1) ?_
      ((k.mass_bound g A).2 s)⟩
  intro q hq
  obtain ⟨m,l⟩ := (mem_filter.mp hq).2
  cases s <;> simp [layer] at m l <;> simp [combined,mult,m,Ne.symm l]

assert_kernel_only reduce_cost
end
end TetraStereo.Clar.XYZ
