import TetraStereo.Combinatorics.UniversalEnergyPolygon

/-!
# Two tests for motion

One tests an actual polygonal motion below a strict ceiling. The other
tests an arbitrary polygonal motion inside a strict coordinate tolerance
of the exact closed sublevel. The nearby feasible point may depend on
the time on the link.
-/
namespace TetraStereo.Combinatorics.Universal.Energy
open Set

variable {α : Type} (D : Formula α) (p : Potential α) (a : ℚ)

def strictF : Formula (α ⊕ p.Aux) :=
  .and ((D.rename Sum.inl).and p.finiteGraph) (.lt p.finiteOutput (.rat a))

def under := {z | z ∈ region D p ∧ p.val z < (a : ℝ)}

theorem image_strict : imageSet (strictF D p a) = under D p a := by
  ext z
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨hd,he⟩ := project D p _ h.1
    exact ⟨hd,he.trans_lt h.2⟩
  rintro ⟨hd,hl⟩
  obtain ⟨w,hw⟩ := p.finite_complete z hd.2
  exact ⟨w,⟨(Formula.holds_rename ..).mpr hd.1,hw⟩,(p.finite_sound z w hw).2.symm.trans_lt hl⟩

def tubeF (xs : List α) (ε : ℚ) : Formula (α ⊕ (α ⊕ p.Aux)) :=
  .and ((levelF D p a).rename Sum.inr) (.all xs fun i =>
    let d : Expr (α ⊕ (α ⊕ p.Aux)) := .var (.inl i) - .var (.inr (.inl i))
    .and (.lt (0 - .rat ε) d) (.lt d (.rat ε)))

variable (xs : List α) (x y : α → ℚ)

theorem image_tube [Fintype α] (full : ∀ i, i ∈ xs) (ε : ℚ) (he : 0 < ε) :
    imageSet (tubeF D p a xs ε) =
      {z | ∃ w ∈ below D p a, dist z w < (ε : ℝ)} := by
  ext z
  have aux (u : α ⊕ p.Aux → ℝ) :
      (tubeF D p a xs ε).Holds (Sum.elim z u) ↔
      (levelF D p a).Holds u ∧ dist z (u ∘ Sum.inl) < (ε : ℝ) := by
    simp [tubeF,Formula.holds_rename,full,dist_pi_lt_iff (show 0 < (ε : ℝ) by exact_mod_cast he),
      Real.dist_eq,abs_lt,Function.comp_def]
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨hl,hd⟩ := (aux u).mp hu
    obtain ⟨ha,hv⟩ := project D p u hl.1
    exact ⟨_,⟨ha,hv.le.trans hl.2⟩,hd⟩
  rintro ⟨w,hw,hd⟩
  obtain ⟨u,rfl,hu⟩ := extend D p w hw.1
  exact ⟨u,(aux u).mpr ⟨⟨hu,(project D p u hu).2.ge.trans hw.2⟩,hd⟩⟩

variable [DecidableEq α]

def direct (n : ℕ) :=
  (pathQuery (strictF D p a) (List.finRange p.size) xs x y n).run

def near (ε : ℚ) (n : ℕ) :=
  (pathQuery (tubeF D p a xs ε) (names p xs) xs x y n).run

variable [Fintype α]

theorem direct_iff (full : ∀ i, i ∈ xs) (n : ℕ) :
    direct D p a xs x y n = true ↔
    ∃ v, Chain (under D p a) (realPoint x) (realPoint y) n v := by
  rw [direct,pathQuery_iff _ _ List.mem_finRange _ full,image_strict]

theorem near_iff (full : ∀ i, i ∈ xs) (ε : ℚ) (he : 0 < ε) (n : ℕ) :
    near D p a xs x y ε n = true ↔
    ∃ v, Chain {z | ∃ w ∈ below D p a, dist z w < (ε : ℝ)}
      (realPoint x) (realPoint y) n v := by
  rw [near,pathQuery_iff _ _ (names_full p xs full) _ full,image_tube _ _ _ _ full ε he]

theorem direct_path (full : ∀ i, i ∈ xs) (hk : Convex ℝ (region D p)) :
    (∃ n, direct D p a xs x y n = true) ↔
    JoinedIn (under D p a) (realPoint x) (realPoint y) := by
  simp_rw [direct_iff _ _ _ _ _ _ full]
  exact (path_iff_chain hk (p.continuousOn_val.mono fun _ h => h.2)).symm

assert_kernel_only image_tube
assert_kernel_only direct_iff
assert_kernel_only near_iff
assert_kernel_only direct_path
end TetraStereo.Combinatorics.Universal.Energy
