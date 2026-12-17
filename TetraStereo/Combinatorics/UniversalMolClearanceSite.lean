import TetraStereo.Combinatorics.UniversalMolClearance

/-! # Straight-line embeddings under the two index classes of bond bounds

The embedded graph assertion includes endpoint contacts and incident bonds,
in addition to the nonincident bond result. A bond is interpreted as a
single straight segment for any positive bond order.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolDecalin
open TetraStereo.OneCenter HexagonStrip Universal.Packing
open private lower_sq upper_sq from TetraStereo.Combinatorics.UniversalMolClearance

variable {m : RawMolecule} {p : Fin m.atomCount → V} {a b c d : Fin m.atomCount}

noncomputable def along (x y : V) (s : ℝ) : V := x + s • (y-x)

theorem site_clearance (h : MolPairs.Holds m law p)
    (ab : 0 < m.bondOrder a b) (ac : a ≠ c) (bc : b ≠ c)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    3/4 < ‖along (p a) (p b) s - p c‖ := by
  have x := (lower_sq h ac).1
  have y := (lower_sq h bc).1
  have u := (upper_sq h ab).1
  have r := segment_clearance x x y y hs (Set.left_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ 1))
  simp only [sub_self,norm_zero,zero_smul,add_zero] at r
  unfold along
  nlinarith only [r,u,norm_nonneg (p a+s • (p b-p a)-p c)]

private theorem ray (h : MolPairs.Holds m law p)
    (ab : 0 < m.bondOrder a b) (ac : a ≠ c) (bc : b ≠ c)
    {s t : ℝ} (hs : 0 ≤ s) (st : s ≤ t)
    (eq : along (p a) (p b) s = along (p a) (p c) t) : t = 0 := by
  by_contra ne
  have pos := lt_of_le_of_ne (hs.trans st) (Ne.symm ne)
  have bounds : s/t ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg hs pos.le,(div_le_one pos).mpr st⟩
  have bad := site_clearance h ab ac bc bounds
  have eq' : s • (p b-p a) = t • (p c-p a) := add_left_cancel eq
  unfold along at bad
  rw [div_eq_inv_mul s t,mul_smul,eq',inv_smul_smul₀ ne,
    show p a + (p c-p a) = p c by abel,sub_self,norm_zero] at bad
  norm_num at bad

private theorem distinct (ab : 0 < m.bondOrder a b) : a ≠ b := by
  intro e
  rw [e,m.bondOrder_self] at ab
  exact lt_irrefl _ ab

theorem incident (h : MolPairs.Holds m law p)
    (ab : 0 < m.bondOrder a b) (ac : 0 < m.bondOrder a c) (bc : b ≠ c)
    {s t : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (eq : along (p a) (p b) s = along (p a) (p c) t) : s = 0 ∧ t = 0 := by
  rcases le_total s t with le|ge
  · have r := ray h ab (distinct ac) bc hs.1 le eq
    exact ⟨le_antisymm (le.trans r.le) hs.1,r⟩
  have r := ray h ac (distinct ab) bc.symm ht.1 ge eq.symm
  exact ⟨r,le_antisymm (ge.trans r.le) ht.1⟩

private theorem one_bond (h : MolPairs.Holds m law p) (ab : 0 < m.bondOrder a b) :
    Function.Injective (along (p a) (p b)) := by
  intro s t eq
  have ne := sub_ne_zero.mpr ((injective h).ne (distinct ab).symm)
  exact (smul_left_inj ne).mp (add_left_cancel eq)

private theorem reverse (x y : V) (s : ℝ) : along x y s = along y x (1-s) := by
  unfold along
  rw [sub_smul,one_smul,← neg_sub x y,smul_neg]
  abel

private theorem turn {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    1-s ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩

/-- Distinct vertices, injective segment parameterizations, no third
vertex on any bond, and intersections of different undirected edges
only at endpoints. Injectivity ensures that these are shared endpoints. -/
def Embedded (m : RawMolecule) (p : Fin m.atomCount → V) : Prop :=
  Function.Injective p ∧
    ∀ a b : Fin m.atomCount, 0 < m.bondOrder a b →
      Function.Injective (along (p a) (p b)) ∧
      (∀ c, a ≠ c → b ≠ c → ∀ s ∈ Set.Icc (0:ℝ) 1, along (p a) (p b) s ≠ p c) ∧
      ∀ c d : Fin m.atomCount, 0 < m.bondOrder c d →
        ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1,
          along (p a) (p b) s = along (p c) (p d) t →
            (a = c ∧ b = d ∧ s = t) ∨ (a = d ∧ b = c ∧ s = 1-t) ∨
            ((s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1))

theorem embedded (h : MolPairs.Holds m law p) : Embedded m p := by
  refine ⟨injective h,fun a b ab => ⟨one_bond h ab,?_,?_⟩⟩
  · intro c ac bc s hs eq
    have bad := site_clearance h ab ac bc hs
    rw [eq,sub_self,norm_zero] at bad
    norm_num at bad
  intro c d cd s hs t ht eq
  have ba : 0 < m.bondOrder b a := (m.bondOrder_symm a b) ▸ ab
  have dc : 0 < m.bondOrder d c := (m.bondOrder_symm c d) ▸ cd
  by_cases ac : a = c
  · subst c
    by_cases bd : b = d
    · subst d
      exact Or.inl ⟨rfl,rfl,one_bond h ab eq⟩
    obtain ⟨u,v⟩ := incident h ab cd bd hs ht eq
    exact Or.inr (Or.inr ⟨Or.inl u,Or.inl v⟩)
  by_cases ad : a = d
  · subst d
    rw [reverse _ _ t] at eq
    by_cases bc : b = c
    · subst c
      exact Or.inr (Or.inl ⟨rfl,rfl,one_bond h ab eq⟩)
    obtain ⟨u,v⟩ := incident h ab dc bc hs (turn ht) eq
    exact Or.inr (Or.inr ⟨Or.inl u,Or.inr (by linarith only [v])⟩)
  by_cases bc : b = c
  · subst c
    rw [reverse _ _ s] at eq
    obtain ⟨u,v⟩ := incident h ba cd ad (turn hs) ht eq
    exact Or.inr (Or.inr ⟨Or.inr (by linarith only [u]),Or.inl v⟩)
  by_cases bd : b = d
  · subst d
    rw [reverse _ _ s,reverse _ _ t] at eq
    obtain ⟨u,v⟩ := incident h ba dc ac (turn hs) (turn ht) eq
    exact Or.inr (Or.inr ⟨Or.inr (by linarith only [u]),Or.inr (by linarith only [v])⟩)
  exact False.elim (separated h ab cd ac ad bc bd s t hs ht eq)

assert_kernel_only site_clearance
assert_kernel_only incident
assert_kernel_only embedded
end TetraStereo.Combinatorics.UniversalStereo.MolDecalin
