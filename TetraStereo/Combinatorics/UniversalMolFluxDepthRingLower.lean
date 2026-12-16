import TetraStereo.Combinatorics.UniversalMolFluxDepthRing

/-!
# A unit-depth rail needs at least n + 1 distinct levels

The n chosen left edges have their projected midpoint at the origin.
Each midpoint lies half a unit above its lower endpoint. Clearance
therefore distinguishes all n lower endpoint heights. None can be
the largest height of the whole drawing.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth.Ring

open HexagonStrip
variable {n k : ℕ} {z : Profile}

private def start (k : ℕ) := 2*k + 1

private noncomputable def low (z : Profile) (k : ℕ) :=
  min (z (start k) false) (z (start k + 1) false)

private theorem within (hk : k < n) : start k + 1 < top n := by
  unfold start top
  omega

private theorem ends (u : units n z) (hk : k < n) :
    let x := z (start k) false
    let y := z (start k + 1) false
    (x = low z k ∧ y = low z k + 1) ∨ (y = low z k ∧ x = low z k + 1) := by
  let x := z (start k) false
  let y := z (start k + 1) false
  have eq : (y-x)^2 = (1:ℝ)^2 := by
    rw [one_pow]
    exact u _ (Nat.lt_of_succ_lt (within hk)) _
  change (x = min x y ∧ y = min x y + 1) ∨ (y = min x y ∧ x = min x y + 1)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e|e
  · rw [min_eq_left (by linarith : x ≤ y)]
    exact Or.inl ⟨rfl,by linarith⟩
  rw [min_eq_right (by linarith : y ≤ x)]
  exact Or.inr ⟨rfl,by linarith⟩

private theorem midpoint (u : units n z) (hk : k < n) :
    arc (place n z) (start k) false (1/2) = !₂[0,0,low z k + 1/2] := by
  have lt := within hk
  have pos : 0 < start k := by simp [start]
  have d : drawing n (start k) false = (-1,-((k+1 : ℕ) : ℝ)) := by
    have e : (start k + 1) / 2 = k + 1 := by unfold start; omega
    have f : start k % 2 = 1 := by unfold start; omega
    simp [drawing,side,show start k ≠ 0 by omega,show start k ≠ top n by omega,e,f]
  have d' : drawing n (start k + 1) false = (1,((k+1 : ℕ) : ℝ)) := by
    have e : (start k + 1 + 1) / 2 = k + 1 := by unfold start; omega
    have f : (start k + 1) % 2 ≠ 1 := by unfold start; omega
    simp [drawing,side,lt.ne,e,f]
  ext i
  fin_cases i <;> simp [arc,place,lift,d,d']
  all_goals rcases ends u hk with ⟨e,f⟩|⟨e,f⟩ <;> linarith

private theorem low_inj (u : units n z) (c : clear n (place n z)) :
    Set.InjOn (low z) (Finset.range n) := by
  intro i hi j hj e
  have a := Finset.mem_range.mp hi
  have b := Finset.mem_range.mp hj
  have half : (1/2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
  have eq := (c _ _ (Nat.lt_of_succ_lt (within a)) (Nat.lt_of_succ_lt (within b))
    false false _ _ half half (by rw [midpoint u a,midpoint u b,e])).1
  have h : start i = start j := by exact_mod_cast add_right_cancel eq
  unfold start at h
  omega

private theorem in_levels (u : units n z) (hk : k < n) :
    low z k ∈ levels n z ∧ low z k + 1 ∈ levels n z := by
  have mem (i : ℕ) (hi : i ≤ top n) : z i false ∈ levels n z :=
    Finset.mem_image.mpr ⟨(i,false),by simp [hi],rfl⟩
  have a := mem (start k) (Nat.le_of_succ_le (within hk).le)
  have b := mem (start k + 1) (within hk).le
  rcases ends u hk with ⟨e,f⟩|⟨e,f⟩
  · exact ⟨e ▸ a,f ▸ b⟩
  exact ⟨e ▸ b,f ▸ a⟩

theorem lower {n : ℕ} {z : Profile} (u : units n z) (c : clear n (place n z)) :
    n < (levels n z).card := by
  have ne : (levels n z).Nonempty :=
    ⟨z 0 false,Finset.mem_image.mpr ⟨(0,false),by simp,rfl⟩⟩
  have strict : (Finset.range n).image (low z) ⊂ levels n z := by
    constructor
    · intro x hx
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
      exact (in_levels u (Finset.mem_range.mp hk)).1
    intro rev
    obtain ⟨k,hk,e⟩ := Finset.mem_image.mp (rev (Finset.max'_mem _ ne))
    have le := Finset.le_max' _ _ (in_levels u (Finset.mem_range.mp hk)).2
    linarith
  simpa only [Finset.card_image_iff.mpr (low_inj u c),Finset.card_range]
    using Finset.card_lt_card strict

assert_kernel_only lower

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth.Ring
