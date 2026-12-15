import TetraStereo.Combinatorics.UniversalPlaneAssembly
import TetraStereo.Combinatorics.UniversalPlaneHubRange

/-!
# Sharp tolerance for the entire distance construction

A common squared-distance band containing 41/16 encodes precisely
not-all-equal satisfiability until its width reaches one. Starting
at that width every input assignment extends to an injective placement,
including assignments with uniformly signed clauses.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane.Copies
open NAE HexagonStrip

private theorem separated_hub (t l h : ℝ) (mem : 41/16 ∈ Set.Icc l h)
    (width : 1 ≤ h-l) (a b c : Bool) :
    ∃ q : V, (t-1 ≤ q 0 ∧ q 0 ≤ t+1) ∧ 0 < q 1 ∧ Hub.Band t l h a b c q := by
  by_cases same : a = b ∧ b = c
  · rcases same with ⟨rfl, rfl⟩
    have pos : 0 < h-1 := by linarith only [mem.2]
    let q : V := !₂[t, Real.sqrt (h-1), if a then 1 else -1]
    have x : q 0 = t := rfl
    have y : (q 1)^2 = h-1 := Real.sq_sqrt pos.le
    have z : q 2 = if a then 1 else -1 := rfl
    refine ⟨q, by rw [x]; constructor <;> linarith, Real.sqrt_pos.mpr pos, ?_⟩
    simp only [Hub.Band, Set.mem_Icc, Hub.tip_dist, x, y, z]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨left, mid, right⟩ := Hub.fits t a b c same
  refine ⟨Hub.point t a b c, Hub.near t a b c, Hub.above t a b c, ?_⟩
  rw [Hub.Band, left, mid, right]
  exact ⟨mem, mem, mem⟩

variable {n m : ℕ} (C : Fin m → Clause n) (l h : ℝ)

theorem wide_extension (mem : 41/16 ∈ Set.Icc l h) (width : 1 ≤ h-l) (s : Fin n → Bool) :
    ∃ (g : Fin (n+3*m) → Bool) (z : Fin m → V),
      (∀ x, eval g (origin m x) = eval s x) ∧
      Function.Injective (Sum.elim (NAE.point (bits g)) z) ∧
      Wired C (NAE.point (bits g)) ∧ Legs l h (NAE.point (bits g)) z := by
  obtain ⟨g, old, copy⟩ := extension C s
  have exists_hub (j : Fin m) := separated_hub (center n j) l h mem width
    (eval g (slot n j 0)) (eval g (slot n j 1)) (eval g (slot n j 2))
  choose z near above band using exists_hub
  refine ⟨g, z, old, layout_separated near (fun j => (above j).ne'),
    (wired_iff C g).mpr ?_, (legs_iff l h g z).mpr band⟩
  exact fun j k => (copy j k).trans (old _).symm

private theorem wide_any (mem : 41/16 ∈ Set.Icc l h) (width : 1 ≤ h-l) : System C l h := by
  obtain ⟨g, z, _, inj, wires, legs⟩ := wide_extension C l h mem width (fun _ => false)
  exact ⟨_, z, inj, reads (bits g), wires, legs⟩

theorem wide (_hl : 0 ≤ l) (mem : 41/16 ∈ Set.Icc l h) (width : 1 ≤ h-l) :
    System C l h := wide_any C l h mem width

theorem system_iff (hl : 0 ≤ l) (mem : 41/16 ∈ Set.Icc l h) :
    System C l h ↔ (∃ s, ∀ j, Accepts s (C j)) ∨ 1 ≤ h-l := by
  rcases lt_or_ge (h-l) 1 with narrow | width
  · rw [narrow_iff C l h hl mem narrow, or_iff_left (not_le.mpr narrow)]
  exact iff_of_true (wide C l h hl mem width) (.inr width)

theorem tolerance_iff (δ : ℝ) (hd : 0 ≤ δ) :
    System C (41/16 - δ) (41/16 + δ) ↔ (∃ s, ∀ j, Accepts s (C j)) ∨ 1/2 ≤ δ := by
  have mem : 41/16 ∈ Set.Icc (41/16 - δ) (41/16 + δ) := ⟨by linarith, by linarith⟩
  rcases lt_or_ge δ (1/2) with narrow | width
  · rw [narrow_iff C _ _ (by linarith) mem (by linarith), or_iff_left (not_le.mpr narrow)]
  exact iff_of_true (wide_any C _ _ mem (by linarith)) (.inr width)

assert_kernel_only wide_extension
assert_kernel_only wide
assert_kernel_only system_iff
assert_kernel_only tolerance_iff

end TetraStereo.Combinatorics.UniversalStereo.Plane.Copies
