import TetraStereo.Combinatorics.UniversalMolFluxDepthRing

/-!
# Two families of crossings inside the left rail

The ordinate of interior site i is side(i) times (i/2 + 1/4), shifted
by −1/4. This identity works for both parities. Edges two places apart
cross at their midpoints. Edges three places apart meet in projection
at parameters 2/3 on the first and 1/3 on the second.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth.Ring

open HexagonStrip
variable {n i : ℕ} {z : Profile}

private theorem ordinate (i : ℕ) :
    side i * (((i+1)/2 : ℕ) : ℝ) = side i * ((i:ℝ)/2 + 1/4) - 1/4 := by
  by_cases h : i % 2 = 1
  · have e : (2:ℝ) * (((i+1)/2 : ℕ) : ℝ) = i + 1 := by
      exact_mod_cast (show 2*((i+1)/2) = i+1 by omega)
    simp only [side,h,↓reduceIte]
    linarith
  have e : (2:ℝ) * (((i+1)/2 : ℕ) : ℝ) = i := by
    exact_mod_cast (show 2*((i+1)/2) = i by omega)
  simp only [side,h,↓reduceIte]
  linarith

private theorem interior_site (z : Profile) (hi : 1 ≤ i) (hl : i ≤ 2*n) :
    place n z i false = !₂[side i,side i * ((i:ℝ)/2 + 1/4) - 1/4,z i false] := by
  simp [place,lift,drawing,show i ≠ 0 by omega,show i ≠ top n by unfold top; omega,ordinate]

private theorem side_next (i : ℕ) : side (i+1) = -side i := by
  unfold side
  split_ifs <;> first | omega | norm_num

theorem avoid_two (c : clear n (place n z)) (hi : 1 ≤ i) (last : i+2 < 2*n) :
    z i false + z (i+1) false ≠ z (i+2) false + z (i+3) false := by
  intro hz
  have half : (1/2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
  have eq : arc (place n z) i false (1/2) = arc (place n z) (i+2) false (1/2) := by
    rw [arc,arc,interior_site z hi (by omega),interior_site (i:=i+1) z (by omega) (by omega),
      interior_site (i:=i+2) z (by omega) (by omega),
      interior_site (i:=i+2+1) z (by omega) (by omega)]
    ext j
    fin_cases j <;> simp [side_next] <;> first | ring1 | linarith
  have e := (c i (i+2) (by unfold top; omega) (by unfold top; omega)
    false false _ _ half half eq).1
  push_cast at e
  linarith

theorem avoid_three (c : clear n (place n z)) (hi : 1 ≤ i) (last : i+3 < 2*n) :
    z i false + 2*z (i+1) false ≠ 2*z (i+3) false + z (i+4) false := by
  intro hz
  have a : (2/3 : ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
  have b : (1/3 : ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
  have eq : arc (place n z) i false (2/3) = arc (place n z) (i+3) false (1/3) := by
    rw [arc,arc,interior_site z hi (by omega),interior_site (i:=i+1) z (by omega) (by omega),
      interior_site (i:=i+3) z (by omega) (by omega),
      interior_site (i:=i+3+1) z (by omega) (by omega)]
    ext j
    fin_cases j <;> simp [side_next] <;> first | ring1 | linarith
  have e := (c i (i+3) (by unfold top; omega) (by unfold top; omega)
    false false _ _ a b eq).1
  push_cast at e
  linarith

assert_kernel_only avoid_two
assert_kernel_only avoid_three

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth.Ring
