import TetraStereo.Combinatorics.UniversalMolIdealThreeMotion

/-!
# Three published carbon coordinate sets in one fixed cycle order

Michel et al., JACS (2019), DOI 10.1021/jacs.8b13131.s001, p. S-19.
Only the carbon coordinates are used. Integer units are 10⁻⁶ Å.
Cycle indices 0 to 15 correspond to carbon labels
1, 3, 5, 7, 9, 11, 13, 15, 16, 14, 12, 10, 8, 6, 4, 2.
The continuation of the left column for 6a′ is at top right.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolIdeal.Michel

abbrev Points := Fin 16 → Fin 3 → ℤ

def reactant : Points :=
  ![![-2217314,-18034,3285],
    ![-2822568,54211,-1201702],
    ![-2071745,167062,-2454733],
    ![-793631,-244260,-2582293],
    ![79259,-8421,-3723105],
    ![1431013,-44761,-3663536],
    ![2210139,-228956,-2435986],
    ![1869646,315154,-1248571],
    ![2473945,12748,37460],
    ![1875696,388430,1188163],
    ![2297712,16013,2532354],
    ![1480686,-72039,3607678],
    ![23549,74571,3602178],
    ![-759222,-269981,2558289],
    ![-2204905,-104514,2472726],
    ![-2875193,-50236,1297159]]

def transition : Points :=
  ![![-2261142,-88897,0],
    ![-2876159,-2260,-1253587],
    ![-2160223,33479,-2464222],
    ![-777588,-185993,-2546935],
    ![46647,25858,-3651995],
    ![1454742,-74996,-3628295],
    ![2280091,-92245,-2492656],
    ![1897881,325916,-1209602],
    ![2533166,26821,0],
    ![1897881,325916,1209602],
    ![2280091,-92245,2492656],
    ![1454742,-74996,3628295],
    ![46647,25858,3651995],
    ![-777588,-185993,2546935],
    ![-2160223,33479,2464222],
    ![-2876159,-2260,1253587]]

def product : Points :=
  ![![-2217314,-18034,-3285],
    ![-2875193,-50236,-1297159],
    ![-2204905,-104514,-2472726],
    ![-759222,-269981,-2558289],
    ![23549,74571,-3602178],
    ![1480686,-72039,-3607678],
    ![2297712,16013,-2532354],
    ![1875696,388430,-1188163],
    ![2473945,12748,-37460],
    ![1869646,315154,1248571],
    ![2210139,-228956,2435986],
    ![1431013,-44761,3663536],
    ![79259,-8421,3723105],
    ![-793631,-244260,2582293],
    ![-2071745,167062,2454733],
    ![-2822568,54211,1201702]]

def iedge (p : Points) (i : Fin 16) : Fin 3 → ℤ := fun j => p (i+1) j - p i j

def idet (a b c : Fin 3 → ℤ) : ℤ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) + a 1 * (b 2 * c 0 - b 0 * c 2) +
  a 2 * (b 0 * c 1 - b 1 * c 0)

def pair (a b c d : Fin 3 → ℤ) : ℤ :=
  (a 1*b 2-a 2*b 1)*(c 1*d 2-c 2*d 1) + (a 2*b 0-a 0*b 2)*(c 2*d 0-c 0*d 2) +
  (a 0*b 1-a 1*b 0)*(c 0*d 1-c 1*d 0)

def pick (p q : Points) (w : Bool) := if w then q else p

def Strong (p q : Points) (i : Fin 16) (t n : ℤ) : Prop :=
  ∀ a b c d : Bool, 0 < t * idet (iedge (pick p q a) i) (iedge (pick p q b) (i+1))
    (iedge (pick p q c) (i+2)) ∧
    0 < n * pair (iedge (pick p q a) i) (iedge (pick p q b) (i+1))
      (iedge (pick p q c) (i+1)) (iedge (pick p q d) (i+2))

end TetraStereo.Combinatorics.UniversalStereo.MolIdeal.Michel
