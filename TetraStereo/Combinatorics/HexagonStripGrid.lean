import TetraStereo.Combinatorics.HexagonRealizeEdges

/-!
# Two explicit carbon configurations on 21 sites

Multiply these integer triples by 1 / (81 √3) to obtain physical coordinates
in bond units. The two configurations release the first and last internal
turn respectively. They correspond to the two end choices 31 and 124 in
the seven-bit enumeration, after rigid motion. All geometric conclusions
are verified directly, independently of the origin of the coordinates.
-/

namespace TetraStereo.Combinatorics.HexagonStrip

abbrev Grid := ℤ × ℤ × ℤ

def gridAt (r i : ℕ) (j : Fin 3) : Grid :=
  let row : Grid × Grid × Grid := if r = 0 then
    match i with
    | 0 => ((0,-81,81), (81,0,0), (0,81,-81))
    | 1 => ((-81,0,162), (-54,135,135), (-81,162,0))
    | 2 => ((-216,-27,135), (-279,90,90), (-216,135,-27))
    | 3 => ((-225,-126,36), (-294,-75,-75), (-225,36,-126))
    | 4 => ((-96,-165,-3), (-79,-140,-140), (-96,-3,-165))
    | 5 => ((-1,-92,70), (-18,45,45), (-1,70,-92))
    | _ => ((128,-131,31), (197,-20,-20), (128,31,-131))
  else
    match i with
    | 0 => ((0,-81,81), (-27,54,54), (0,81,-81))
    | 1 => ((135,-108,54), (198,9,9), (135,54,-108))
    | 2 => ((144,-207,-45), (81,-162,-162), (144,-45,-207))
    | 3 => ((279,-234,-72), (306,-207,-207), (279,-72,-234))
    | 4 => ((360,-153,9), (441,-72,-72), (360,9,-153))
    | 5 => ((279,-72,90), (306,63,63), (279,90,-72))
    | _ => ((144,-99,63), (81,18,18), (144,63,-99))
  if j=0 then row.1 else if j=1 then row.2.1 else row.2.2

def outer (r : ℕ) (p : Site 6) : Grid := gridAt r p.1.val p.2

noncomputable section

def sc : ℝ := Real.sqrt (1 / 19683)

theorem sc_pos : 0 < sc := Real.sqrt_pos.mpr (by norm_num)

theorem sc_sq : sc ^ 2 = 1 / 19683 := Real.sq_sqrt (by norm_num)

def liftGrid (p : Grid) : V := !₂[sc * p.1, sc * p.2.1, sc * p.2.2]

def outerA (r i : ℕ) := liftGrid (gridAt r i 0)
def outerX (r i : ℕ) := liftGrid (gridAt r i 1)
def outerB (r i : ℕ) := liftGrid (gridAt r i 2)

theorem site_outer (r : ℕ) (p : Site 6) :
    site (outerA r) (outerX r) (outerB r) p = liftGrid (outer r p) := by
  obtain ⟨i,j⟩ := p
  fin_cases j <;> rfl

assert_kernel_only site_outer
assert_kernel_only sc_sq

end

end TetraStereo.Combinatorics.HexagonStrip
