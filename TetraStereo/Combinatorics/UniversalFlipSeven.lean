import TetraStereo.Combinatorics.UniversalFlipBridge
import TetraStereo.Combinatorics.UniversalFlipMinor
import TetraStereo.Combinatorics.HexagonRuntimeMeter

/-!
# An exact arithmetic test on six independent intervals

The data are squared distances, with no rounding or square roots.
The three leading minors of each of seven matrices suffice. Cost is
for the eager fixed-arity rational RAM from HexagonRuntimeMeter.
-/

namespace TetraStereo.Combinatorics.Universal.Flip
open UniversalStereo.Shape HexagonCage.Runtime

structure Six where
  ab : ℚ
  ac : ℚ
  ad : ℚ
  bc : ℚ
  bd : ℚ
  cd : ℚ
  deriving Repr, DecidableEq

noncomputable def Six.table (s : Six) : Table :=
  ![![0, s.ab, s.ac, s.ad], ![s.ab, 0, s.bc, s.bd],
    ![s.ac, s.bc, 0, s.cd], ![s.ad, s.bd, s.cd, 0]]

theorem Six.clean (s : Six) : Clean s.table := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  intro i
  fin_cases i <;> rfl

abbrev Bits := Fin 4 → Bool

def seven : List Bits :=
  [![false,false,false,true], ![false,false,true,false], ![false,false,true,true],
   ![false,true,false,false], ![false,true,false,true], ![false,true,true,false],
   ![false,true,true,true]]

private theorem bits_mem (c : Bits) (zero : c 0 = false) (h : Split c) : c ∈ seven := by
  have e : c = ![false,c 1,c 2,c 3] := by
    funext i
    fin_cases i
    · exact zero
    all_goals rfl
  rw [e] at h ⊢
  cases h1 : c 1 <;> cases h2 : c 2 <;> cases h3 : c 3
  · rw [h1,h2,h3] at h
    obtain ⟨i,j,ne⟩ := h
    exact (ne (by fin_cases i <;> fin_cases j <;> rfl)).elim
  all_goals simp [seven]

def pick (lo hi : Six) (c : Bits) : Six :=
  ⟨if c 0 = c 1 then hi.ab else lo.ab, if c 0 = c 2 then hi.ac else lo.ac,
   if c 0 = c 3 then hi.ad else lo.ad, if c 1 = c 2 then hi.bc else lo.bc,
   if c 1 = c 3 then hi.bd else lo.bd, if c 2 = c 3 then hi.cd else lo.cd⟩

theorem pick_table (lo hi : Six) (c : Bits) :
    (pick lo hi c).table = cut lo.table hi.table c := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [pick,Six.table,cut] <;> split_ifs <;> first | rfl | grind

def test (s : Six) : Bool :=
  let a := (s.ab + s.ac - s.bc) / 2
  let b := (s.ab + s.ad - s.bd) / 2
  let c := (s.ac + s.ad - s.cd) / 2
  decide (0 < s.ab) && decide (0 < s.ab*s.ac - a^2) &&
    decide (0 < s.ab*s.ac*s.ad + 2*a*b*c - s.ab*c^2 - s.ac*b^2 - s.ad*a^2)

private theorem det_table (s : Six) :
    (gramOf s.table).det =
    let a := ((s.ab:ℝ) + s.ac - s.bc) / 2
    let b := ((s.ab:ℝ) + s.ad - s.bd) / 2
    let c := ((s.ac:ℝ) + s.ad - s.cd) / 2
    (s.ab:ℝ)*s.ac*s.ad + 2*a*b*c - s.ab*c^2 - s.ac*b^2 - s.ad*a^2 := by
  simp [Matrix.det_fin_three,gramOf,Six.table]
  ring

theorem test_iff (s : Six) : test s = true ↔ PD s.table := by
  have d (i : Fin 3) : gramOf s.table i i = s.table 0 i.succ := by
    rw [gramOf,Matrix.of_apply,s.clean.2]
    ring
  rw [pd_iff s.clean,pos_iff _ (herm s.clean),det_table,d,d]
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,and_assoc]
  change _ ↔ (0:ℝ) < s.ab ∧ 0 < (s.ab:ℝ)*s.ac -
    (((s.ab:ℝ) + s.ac - s.bc) / 2)^2 ∧ _
  norm_cast

def locked (lo hi : Six) : Bool := seven.all (fun c => test (pick lo hi c))

theorem locked_iff (lo hi : Six) (ord : ∀ i j, lo.table i j ≤ hi.table i j) :
    locked lo hi = true ↔ ∀ s, Box lo.table hi.table s → PD s := by
  rw [locked,List.all_eq_true]
  simp only [test_iff,pick_table]
  constructor
  · intro h
    exact (cut_iff_at _ _ ord 0).mp fun c e s => h c (bits_mem c e s)
  exact fun h c _ => h _ (cut_box _ _ ord c)

assert_kernel_only Six.clean
assert_kernel_only pick_table
assert_kernel_only test_iff
assert_kernel_only locked_iff

end TetraStereo.Combinatorics.Universal.Flip
