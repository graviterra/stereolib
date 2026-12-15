import TetraStereo.Combinatorics.UniversalContactChart

/-!
# Endpoint signs and one evaluation of every missing distance

When a strict reversal is requested the starting marks determine
the entire distance table at the common flattening parameter.
Any mark ambiguity on a maximal tip vanishes at that parameter.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan
open HexagonStrip Set
noncomputable section

variable {J E : Type} {l L M : ℝ} {k : J → ℝ} {p q z : (Fin 3 ⊕ J) → V}
  {b : J → Bool} {es : List E} {i j : E → J} {lo hi : E → ℝ}

private theorem inherit_mark {r : Bool} {x y : ℝ} (m : Marked r x)
    (nz : x ≠ 0) (same : 0 ≤ x*y) : Marked r y := by
  cases r
  · have h : x < 0 := lt_of_le_of_ne (show x ≤ 0 from m) nz
    exact le_of_not_gt fun pos => (mul_neg_of_neg_of_pos h pos).not_ge same
  have h : 0 < x := lt_of_le_of_ne (show 0 ≤ x from m) (Ne.symm nz)
  exact le_of_not_gt fun neg => (mul_neg_of_pos_of_neg h neg).not_ge same

theorem Marks.boundary (mark : Marks b p) (peak : Peak k M) (hl : 0 < l)
    (hk : ∀ i, 0 < k i) (hp : Model l L k p) (pos : 0 < 4-M)
    (hz : AtBase k (4-M) z) (same : Compatible p z) : Marks b z := by
  intro r
  rcases (peak.1 r).eq_or_lt with e|lt
  · simp [Marked,hz.flat pos hk e]
  exact inherit_mark (mark r) (peak.nonzero hl hk hp lt) (same r)

theorem boundary_compatible (peak : Peak k M) (hl : 0 < l)
    (hk : ∀ i, 0 < k i) (pos : 0 < 4-M) (hz : AtBase k (4-M) z)
    (same : Compatible p z) (path : JoinedIn {x | Model l L k x} p q) :
    Compatible q z := by
  intro r
  rcases (peak.1 r).eq_or_lt with e|lt
  · rw [hz.flat pos hk e,mul_zero]
  have nz := peak.nonzero hl hk path.source_mem lt
  have okay : 0 ≤ orient (p ∘ cell r) * orient (q ∘ cell r) := by
    by_contra! bad
    obtain ⟨w,m,flat⟩ := Tree.must_zero path (cell r) bad
    exact peak.nonzero hl hk m lt flat
  have h := mul_nonneg okay (same r)
  rw [mul_mul_mul_comm,← sq] at h
  exact nonneg_of_mul_nonneg_right h (sq_pos_of_ne_zero nz)

theorem motion_bands [Finite J] [Nonempty J]
    (peak : Peak k M) (hl : 0 < l) (hk : ∀ i, 0 < k i)
    (hp : p ∈ System l L k (Contacts es i j lo hi))
    (hq : q ∈ System l L k (Contacts es i j lo hi)) (mark : Marks b p) :
    JoinedIn (System l L k (Contacts es i j lo hi)) p q ↔
      JoinedIn {z | Model l L k z} p q ∧
      (¬ Compatible p q → FitsBands es i j lo hi (4-M) k b (4-M)) := by
  have screen := contacts_screen es i j lo hi
  constructor
  · intro path
    refine ⟨path.mono (fun _ h => h.1),fun flip => ?_⟩
    obtain ⟨band,z,ok,base,same,_⟩ := must_visit peak hl hk path flip
    have pos := hl.trans_le band.1
    exact ((mark.boundary peak hl hk hp.1 pos base same).bands base pos
      le_rfl (peak.strict hk)).mpr ok
  rintro ⟨path,check⟩
  by_cases same : Compatible p q
  · exact same.join hl hk screen hp hq
  have test := check same
  unfold Compatible at same
  push Not at same
  obtain ⟨r,opp⟩ := same
  obtain ⟨w,hw,zero⟩ := Tree.must_zero path (cell r) opp
  have band := (peak.boundary hl hk hw zero).1
  have pos := hl.trans_le band.1
  obtain ⟨z,base,m⟩ := peak.marked hk pos le_rfl b
  have a := mark.compatible m
  have ok := (m.bands base pos le_rfl (peak.strict hk)).mp test
  exact (waypoint peak hl hk screen hp hq).mpr
    (Or.inr ⟨band,z,ok,base,a,boundary_compatible peak hl hk pos base a path⟩)

assert_kernel_only Marks.boundary
assert_kernel_only boundary_compatible
assert_kernel_only motion_bands
end
end TetraStereo.Combinatorics.Universal.Flip.Fan
