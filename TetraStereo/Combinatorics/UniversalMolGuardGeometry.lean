import TetraStereo.Combinatorics.UniversalMolClearanceSite
import TetraStereo.Combinatorics.UniversalMolQuery

/-! # A local criterion for straight-line embedding, independent of the pair law

A third-site test includes isolated sites. It also rules out every
overlap of two incident edges. The only remaining edge pairs to test
are those with four different endpoints.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolGuard
open TetraStereo.OneCenter HexagonStrip MolQuery

open MolDecalin
open private reverse turn distinct from TetraStereo.Combinatorics.UniversalMolClearanceSite

def Sites (m : RawMolecule) (p : PointMap m) :=
  ∀ a b : Fin m.atomCount, 0 < m.bondOrder a b →
    ∀ c, a ≠ c → b ≠ c → ∀ s ∈ Set.Icc (0:ℝ) 1, along (p a) (p b) s ≠ p c

def Pairs (m : RawMolecule) (p : PointMap m) :=
  ∀ a b : Fin m.atomCount, 0 < m.bondOrder a b →
    ∀ c d : Fin m.atomCount, 0 < m.bondOrder c d →
      a ≠ c → a ≠ d → b ≠ c → b ≠ d → Separated (p a) (p b) (p c) (p d)

variable {m : RawMolecule} {p : PointMap m} {a b c d : Fin m.atomCount}

private theorem scaled (h : Sites m p) (ab : 0 < m.bondOrder a b)
    (ac : a ≠ c) (bc : b ≠ c) {s t : ℝ} (hs : 0 ≤ s) (le : s ≤ t)
    (eq : along (p a) (p b) s = along (p a) (p c) t) : t = 0 := by
  by_contra ne
  have ht := lt_of_le_of_ne (hs.trans le) (Ne.symm ne)
  have scaledEq : s • (p b-p a) = t • (p c-p a) := add_left_cancel eq
  apply h a b ab c ac bc (s/t) ⟨div_nonneg hs ht.le,(div_le_one ht).mpr le⟩
  rw [along,div_eq_inv_mul,mul_smul,scaledEq,inv_smul_smul₀ ne]
  abel

theorem Sites.incident (h : Sites m p) (ab : 0 < m.bondOrder a b)
    (ac : 0 < m.bondOrder a c) (bc : b ≠ c)
    {s t : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (eq : along (p a) (p b) s = along (p a) (p c) t) : s = 0 ∧ t = 0 := by
  rcases le_total s t with le|ge
  · have r := scaled h ab (distinct ac) bc hs.1 le eq
    exact ⟨le_antisymm (le.trans r.le) hs.1,r⟩
  have r := scaled h ac (distinct ab) bc.symm ht.1 ge eq.symm
  exact ⟨r,le_antisymm (ge.trans r.le) ht.1⟩

theorem of_local (inj : Function.Injective p) (sites : Sites m p) (pairs : Pairs m p) :
    Embedded m p := by
  refine ⟨inj,fun a b ab => ?_⟩
  have one : Function.Injective (along (p a) (p b)) := by
    intro s t e
    exact (smul_left_inj (sub_ne_zero.mpr (inj.ne (distinct ab).symm))).mp (add_left_cancel e)
  refine ⟨one,sites a b ab,?_⟩
  intro c d cd s hs t ht eq
  have ba : 0 < m.bondOrder b a := (m.bondOrder_symm a b) ▸ ab
  have dc : 0 < m.bondOrder d c := (m.bondOrder_symm c d) ▸ cd
  by_cases ac : a = c
  · subst c
    by_cases bd : b = d
    · subst d
      exact Or.inl ⟨rfl,rfl,one eq⟩
    obtain ⟨u,v⟩ := sites.incident ab cd bd hs ht eq
    exact Or.inr (Or.inr ⟨Or.inl u,Or.inl v⟩)
  by_cases ad : a = d
  · subst d
    rw [reverse _ _ t] at eq
    by_cases bc : b = c
    · subst c
      exact Or.inr (Or.inl ⟨rfl,rfl,one eq⟩)
    obtain ⟨u,v⟩ := sites.incident ab dc bc hs (turn ht) eq
    exact Or.inr (Or.inr ⟨Or.inl u,Or.inr (by linarith only [v])⟩)
  by_cases bc : b = c
  · subst c
    rw [reverse _ _ s] at eq
    obtain ⟨u,v⟩ := sites.incident ba cd ad (turn hs) ht eq
    exact Or.inr (Or.inr ⟨Or.inr (by linarith only [u]),Or.inl v⟩)
  by_cases bd : b = d
  · subst d
    rw [reverse _ _ s,reverse _ _ t] at eq
    obtain ⟨u,v⟩ := sites.incident ba dc ac (turn hs) (turn ht) eq
    exact Or.inr (Or.inr ⟨Or.inr (by linarith only [u]),Or.inr (by linarith only [v])⟩)
  exact False.elim (pairs a b ab c d cd ac ad bc bd s t hs ht eq)

theorem embedded_iff : Embedded m p ↔ Function.Injective p ∧ Sites m p ∧ Pairs m p := by
  refine ⟨fun h => ⟨h.1,fun a b ab => (h.2 a b ab).2.1,?_⟩,
    fun ⟨inj,sites,pairs⟩ => of_local inj sites pairs⟩
  intro a b ab c d cd ac ad bc bd s t hs ht eq
  rcases (h.2 a b ab).2.2 c d cd s hs t ht eq with same|opp|⟨u,v⟩
  · exact ac same.1
  · exact ad opp.1
  rcases u with rfl|rfl <;> rcases v with rfl|rfl <;>
    simp only [zero_smul,add_zero,one_smul,add_sub_cancel] at eq
  · exact ac (h.1 eq)
  · exact ad (h.1 eq)
  · exact bc (h.1 eq)
  exact bd (h.1 eq)

assert_kernel_only Sites.incident
assert_kernel_only of_local
assert_kernel_only embedded_iff
end TetraStereo.Combinatorics.UniversalStereo.MolGuard
