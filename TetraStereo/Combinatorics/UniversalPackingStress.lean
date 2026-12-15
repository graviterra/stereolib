import TetraStereo.Combinatorics.UniversalPackingGraph

/-!
# Detecting forces at exposed sites

A site whose loaded neighbors all lie in a strict half-space cannot
balance. The projection estimate uses arbitrary real load signs. At a
height extremum of the loaded sites it applies regardless of the graph.
-/
namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip
open scoped InnerProductSpace

variable {I : Type} [Fintype I] {p : I → V} {w : I → I → ℝ}

theorem exposed_force {i : I} (d : V)
    (ha : ∀ j k, w i j ≠ 0 → w i k ≠ 0 → j ≠ k → ⟪p j-p i,p k-p i⟫_ℝ ≤ 0)
    (ex : ∃ j, w i j ≠ 0)
    (top : ∀ j, w i j ≠ 0 → ⟪d,p j⟫_ℝ < ⟪d,p i⟫_ℝ) :
    (∑ j, w i j • (p j-p i)) ≠ 0 := by
  classical
  let v (j : I) : V := if w i j = 0 then 0 else p j-p i
  have k : ∀ j l, j ≠ l → ⟪v j,v l⟫_ℝ ≤ 0 := by
    intro j l ne
    by_cases a : w i j = 0
    · simp [v,a]
    by_cases b : w i l = 0
    · simp [v,b]
    simpa [v,a,b] using ha j l a b ne
  have pos (j : I) (h : w i j ≠ 0) : 0 < |w i j| * ⟪-d,v j⟫_ℝ := by
    apply mul_pos (abs_pos.mpr h)
    rw [show v j = p j-p i from if_neg h,inner_neg_left,inner_sub_right]
    exact neg_pos.mpr (sub_neg.mpr (top j h))
  obtain ⟨j,hj⟩ := ex
  have z : 0 < ∑ l, |w i l| * ⟪-d,v l⟫_ℝ := by
    refine Finset.sum_pos' (fun l _ => ?_) ⟨j,Finset.mem_univ j,pos j hj⟩
    by_cases h : w i l = 0
    · simp [h]
    exact (pos l h).le
  intro eq
  have e : (∑ l, w i l • v l) = 0 := by
    refine Eq.trans (Finset.sum_congr rfl ?_) eq
    intro l _
    by_cases h : w i l = 0 <;> simp [v,h]
  have b := hemisphere_bound k (-d) Finset.univ (w i)
  rw [e,norm_zero,mul_zero] at b
  exact z.not_ge b

/-- In fact only symmetry of the support of the load is needed. -/
theorem peak_force {d : V} (h : Function.Injective (fun i => ⟪d,p i⟫_ℝ))
    (loop : ∀ i, w i i = 0) (paired : ∀ i j, w i j ≠ 0 → w j i ≠ 0)
    (ha : ∀ i j k, w i j ≠ 0 → w i k ≠ 0 → j ≠ k → ⟪p j-p i,p k-p i⟫_ℝ ≤ 0)
    (ex : ∃ i j, w i j ≠ 0) :
    ∃ i, (∑ j, w i j • (p j-p i)) ≠ 0 ∧
      ∀ k l, w k l ≠ 0 → ⟪d,p k⟫_ℝ ≤ ⟪d,p i⟫_ℝ := by
  classical
  let s := Finset.univ.filter fun i => ∃ j, w i j ≠ 0
  have mem (i : I) : i ∈ s ↔ ∃ j, w i j ≠ 0 := by simp [s]
  obtain ⟨a,load⟩ := ex
  obtain ⟨i,hi,top⟩ := s.exists_max_image (fun k => ⟪d,p k⟫_ℝ) ⟨a,(mem a).mpr load⟩
  refine ⟨i,exposed_force d (ha i) ((mem i).mp hi) ?_,fun k l e =>
    top k ((mem k).mpr ⟨l,e⟩)⟩
  intro j e
  apply lt_of_le_of_ne (top j ((mem j).mpr ⟨i,paired i j e⟩))
  exact fun eq => e (by rw [h eq,loop])

namespace Net
variable (G : Net I)

theorem no_self_stress (hp : Function.Injective p) (ha : G.Nonacute p) (w : I → I → ℝ)
    (sym : ∀ i j, w i j = w j i) (support : ∀ i j, w i j ≠ 0 → G.edge i j)
    (balance : ∀ i, ∑ j, w i j • (p j-p i) = 0) : ∀ i j, w i j = 0 := by
  obtain ⟨d,hd⟩ := height_injective hp
  have loop (i : I) : w i i = 0 := by
    by_contra e
    exact G.loopless i (support i i e)
  intro i j
  by_contra e
  obtain ⟨k,bad,_⟩ := peak_force hd loop (fun a b h => by rwa [sym b a])
    (fun a b c x y => ha a b c (support a b x) (support a c y)) ⟨i,j,e⟩
  exact bad (balance k)

theorem load_unique (hp : Function.Injective p) (ha : G.Nonacute p) (w z : I → I → ℝ)
    (sym : ∀ i j, w i j = w j i) (support : ∀ i j, w i j ≠ 0 → G.edge i j)
    (sym' : ∀ i j, z i j = z j i) (support' : ∀ i j, z i j ≠ 0 → G.edge i j)
    (eq : ∀ i, ∑ j, w i j • (p j-p i) = ∑ j, z i j • (p j-p i)) : w = z := by
  have h := G.no_self_stress hp ha (fun i j => w i j-z i j)
    (fun i j => congrArg₂ (· - ·) (sym i j) (sym' i j))
    (by
      intro i j diff
      by_cases e : w i j = 0
      · exact support' i j (fun f => diff (sub_eq_zero.mpr (e.trans f.symm)))
      exact support i j e)
    (by
      intro i
      simp only [sub_smul,Finset.sum_sub_distrib,eq i,sub_self])
  exact funext fun i => funext fun j => sub_eq_zero.mp (h i j)

end Net

assert_kernel_only Net.no_self_stress
assert_kernel_only Net.load_unique
assert_kernel_only exposed_force
assert_kernel_only peak_force
end TetraStereo.Combinatorics.Universal.Packing
