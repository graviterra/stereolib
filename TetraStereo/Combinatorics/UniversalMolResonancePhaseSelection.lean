import TetraStereo.Combinatorics.UniversalMolResonancePhaseData
import TetraStereo.Combinatorics.UniversalMolResonancePhaseRoots
import Mathlib.Data.Set.Finite.Lattice

/-!
# Selecting the ground branches from fourteen exchange blocks

Every sector has a one-dimensional block. This guarantees a real
candidate in each spin sector even for an arbitrary collection of
real action matrices of the given sizes. The other blocks enter through
their real determinant roots. Repeated roots are allowed throughout.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase

abbrev BlockMatrices := (b : Block) → Matrix (Fin (dim b)) (Fin (dim b)) ℝ

/-- A level carries total spin, magnetization and zero-field energy. -/
def level (A : BlockMatrices) (s : Fin 4) (m E : ℝ) : Prop :=
  ∃ p : Copy, spin p.1 = s ∧ (mag p : ℝ) = m ∧ Mode (A p.1) E

def energies (A : BlockMatrices) (s : Fin 4) : Set ℝ :=
  {E | ∃ b : Block, spin b = s ∧ Mode (A b) E}

theorem energies_finite (A : BlockMatrices) (s : Fin 4) : (energies A s).Finite := by
  apply (Set.finite_iUnion fun b : Block => mode_finite (A b)).subset
  rintro E ⟨b,_,h⟩
  exact Set.mem_iUnion.mpr ⟨b,h⟩

theorem energies_nonempty (A : BlockMatrices) (s : Fin 4) : (energies A s).Nonempty := by
  fin_cases s
  · exact ⟨_,0,rfl,mode_one (A 0)⟩
  · exact ⟨_,3,rfl,mode_one (A 3)⟩
  · exact ⟨_,8,rfl,mode_one (A 8)⟩
  · exact ⟨_,13,rfl,mode_one (A 13)⟩

private theorem hasLeast (A : BlockMatrices) (s : Fin 4) :
    ∃ E, IsLeast (energies A s) E := by
  let f := energies_finite A s
  obtain ⟨F,hF⟩ := energies_nonempty A s
  obtain ⟨E,hE,low⟩ := f.toFinset.exists_min_image id ⟨F,f.mem_toFinset.mpr hF⟩
  exact ⟨E,f.mem_toFinset.mp hE,fun _ h => low _ (f.mem_toFinset.mpr h)⟩

noncomputable def bottomEnergy (A : BlockMatrices) (s : Fin 4) : ℝ :=
  Classical.choose (hasLeast A s)

theorem bottom_isLeast (A : BlockMatrices) (s : Fin 4) :
    IsLeast (energies A s) (bottomEnergy A s) :=
  Classical.choose_spec (hasLeast A s)

/-- Each sector's energy intercept is the least real determinant root
among its blocks. No choice of a particular radical branch is needed. -/
theorem bottom_iff_det (A : BlockMatrices) (s : Fin 4) (E : ℝ) :
    bottomEnergy A s = E ↔ IsLeast {F : ℝ | ∃ b : Block, spin b = s ∧
      (A b - F • (1 : Matrix (Fin (dim b)) (Fin (dim b)) ℝ)).det = 0} E := by
  simp only [← mode_iff_det]
  exact ⟨fun h => h ▸ bottom_isLeast A s, fun h => (bottom_isLeast A s).unique h⟩

theorem sector_bounds (A : BlockMatrices) : SectorBounds (level A) (bottomEnergy A) where
  lower s _ _ l := by
    obtain ⟨p,hs,_,h⟩ := l
    exact (bottom_isLeast A s).2 ⟨p.1,hs,h⟩
  range s m _ l := by
    obtain ⟨p,rfl,rfl,_⟩ := l
    have bounds : ∀ q : Copy, -((spin q.1).val : ℤ) ≤ mag q ∧
        mag q ≤ ((spin q.1).val : ℤ) := by decide +kernel
    exact_mod_cast bounds p
  top s := by
    obtain ⟨b,hb,h⟩ := (bottom_isLeast A s).1
    refine ⟨⟨b,Fin.last (2*(spin b).val)⟩,hb,?_,h⟩
    simp [mag,hb]
    ring
  bottom s := by
    obtain ⟨b,hb,h⟩ := (bottom_isLeast A s).1
    refine ⟨⟨b,0⟩,hb,?_,h⟩
    simp [mag,hb]

/-- A phase test using only determinants of order at most four.
The selected root can tie any number of other roots. -/
theorem wins_iff_det (A : BlockMatrices) (B : ℝ) (s : Fin 4) :
    Wins (bottomEnergy A) B s ↔
    ∃ b : Block, spin b = s ∧ ∃ E : ℝ, (A b - E • (1 : Matrix (Fin (dim b)) (Fin (dim b)) ℝ)).det = 0 ∧
      ∀ c : Block, ∀ F : ℝ, (A c - F • (1 : Matrix (Fin (dim c)) (Fin (dim c)) ℝ)).det = 0 →
        E - |B| * (s.val : ℝ) ≤ F - |B| * ((spin c).val : ℝ) := by
  simp only [← mode_iff_det]
  constructor
  · intro w
    obtain ⟨b,hb,h⟩ := (bottom_isLeast A s).1
    refine ⟨b,hb,_,h,?_⟩
    intro c F hf
    have le : bottomEnergy A (spin c) ≤ F := (bottom_isLeast A _).2 ⟨c,rfl,hf⟩
    exact (w (spin c)).trans (sub_le_sub le le_rfl)
  · rintro ⟨b,hb,E,h,low⟩ t
    obtain ⟨c,hc,hf⟩ := (bottom_isLeast A t).1
    have le : bottomEnergy A s ≤ E := (bottom_isLeast A _).2 ⟨b,hb,h⟩
    have bound := low c _ hf
    rw [hc] at bound
    exact (sub_le_sub le le_rfl).trans bound

assert_kernel_only energies_finite
assert_kernel_only energies_nonempty
assert_kernel_only bottom_isLeast
assert_kernel_only bottom_iff_det
assert_kernel_only sector_bounds
assert_kernel_only wins_iff_det

end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase
