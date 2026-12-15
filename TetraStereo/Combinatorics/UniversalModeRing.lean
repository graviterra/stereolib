import TetraStereo.Combinatorics.UniversalModeDiscriminant
import TetraStereo.Combinatorics.UniversalModeMeter
import TetraStereo.Combinatorics.UniversalModeSphere

/-! # All nonincident edges in one linear scan after Gram feasibility

Vertices are distinct and no three are collinear. Every pair of nonincident closed segments of the
cyclic polygon must be disjoint. We use only one scalar sign test per
offset, including offsets of order two.
-/
namespace TetraStereo.Combinatorics.Universal.Mode
open HexagonStrip HexagonCage.Runtime Universal.Flip.Fan UniversalStereo
open scoped InnerProductSpace
variable {n : ℕ} [NeZero n]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def nonincident (r k : Fin n) := k ≠ 0 ∧ k+r ≠ 0 ∧ k-r ≠ 0

def polygon (p : Fin n → E) := Function.Injective p ∧ clear p ∧
  ∀ k, nonincident 1 k → ∀ i, apart p (spokes i 1 k)

def RingFits (d : Fin n → ℚ) :=
  3 ≤ n ∧ ∃ y : Fin n → V, profile y = (fun j => (d j : ℝ)) ∧ polygon y

def OpenGap (d : Fin n → ℚ) (k : Fin n) :=
  d 1 ≤ d k ∨ (d 1-d k)^2 < d (k+1)*d (k-1)

theorem polygon_iff {d : Fin n → ℚ} {p : Fin n → E}
    (h : Table (fun j => (d j : ℝ)) p) :
    polygon p ↔ Pos d ∧ ∀ k, nonincident 1 k → OpenGap d k := by
  have g (pos : Pos d) (k) (hk : nonincident 1 k) (i : Fin n) :
      apart p (spokes i 1 k) ↔ OpenGap d k := by
    have a : 0 < (d (k+1) : ℝ) := by exact_mod_cast pos _ hk.2.1
    have b : 0 < (d (k-1) : ℝ) := by exact_mod_cast pos _ hk.2.2
    rw [apart_iff h i _ _ a b]
    unfold OpenGap
    norm_cast
  rw [polygon,injective_iff h]
  exact and_congr_right fun pos =>
    ⟨fun f k hk => (g pos k hk 0).mp (f.2 k hk 0),fun f =>
      ⟨clear_of_table h ((injective_iff h).mpr pos),fun k hk i => (g pos k hk i).mpr (f k hk)⟩⟩

theorem NoNew.polygon {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {p : Fin n → E} {y : Fin n → F} (h : NoNew p y) (ok : Mode.polygon p) :
    Mode.polygon y := ⟨h.injective ok.1,h.clear ok.2.1,fun k hk i => h.segments (ok.2.2 k hk i)⟩

theorem ring_iff (d : Fin n → ℚ) :
    RingFits d ↔ 3 ≤ n ∧ ((d 0 = 0 ∧ (psdM (anchored d)).out = true) ∧ Pos d) ∧
      ∀ k, nonincident 1 k → OpenGap d k := by
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨y,e,ok⟩
    have h := lift_table y
    rw [e] at h
    obtain ⟨pos,f⟩ := (polygon_iff h).mp ((lift_safe y).polygon ok)
    exact ⟨⟨psd_of_table h,pos⟩,f⟩
  rintro ⟨⟨⟨z,v⟩,pos⟩,f⟩
  obtain ⟨x,h⟩ := table_of_psd z v
  obtain ⟨y,e,g⟩ := flatten x
  exact ⟨y,e.trans (profile_of_table h),g.polygon ((polygon_iff h).mpr ⟨pos,f⟩)⟩

def offsetM (d : Fin n → ℚ) (k : Fin n) : Meter Bool :=
  let skip := ((unitOp (decide (k = 0))).or (unitOp (decide (k+1 = 0)))).or
    (unitOp (decide (k-1 = 0)))
  let left := ((unitOp (d 1)).both (unitOp (d k)) (· - ·)).localOp (· ^ 2)
  let right := ((unitOp (k+1)).localOp d).both ((unitOp (k-1)).localOp d) (· * ·)
  skip.or ((unitOp (decide (d 1 ≤ d k))).or (left.both right (fun a b => decide (a < b))))

theorem offsetM_iff (d : Fin n → ℚ) (k : Fin n) :
    (offsetM d k).out = true ↔ (nonincident 1 k → OpenGap d k) := by
  simp only [offsetM,unitOp,Meter.or,Meter.localOp,Meter.both,Bool.or_eq_true,
    decide_eq_true_eq,nonincident,OpenGap]
  tauto

def ringM (d : Fin n → ℚ) : Meter Bool :=
  (unitOp (decide (3 ≤ n))).and ((cycleM d).next fun t =>
    (fitM d (lookup t)).and ((tipIndicesM n).next fun ks => forAll ks (offsetM d)))

theorem ringM_iff (d : Fin n → ℚ) : (ringM d).out = true ↔ RingFits d := by
  simp only [ringM,Meter.and,Meter.both,Meter.next,cycleM_out,unitOp,Bool.and_eq_true,
    decide_eq_true_eq,fitM_iff,tipIndicesM_out,forAll,List.all_eq_true,List.mem_finRange,
    true_implies,offsetM_iff,ring_iff]

def ringCost (k : ℕ) := 3*k^3 + 10*k^2 + 39*k + 17

theorem ringM_steps (d : Fin n → ℚ) : (ringM d).steps = ringCost n := by
  simp only [ringM,Meter.and,Meter.both,Meter.next,cycleM_steps,fitM_steps,tipIndicesM_out,
    tipIndicesM_steps,forAll,offsetM,Meter.or,Meter.localOp,unitOp,cells_const,
    List.length_finRange,loop,fitCost,ringCost]
  ring

assert_kernel_only polygon_iff
assert_kernel_only NoNew.polygon
assert_kernel_only ring_iff
assert_kernel_only offsetM_iff
assert_kernel_only ringM_iff
assert_kernel_only ringM_steps

#guard !(ringM ![0,1]).out
#guard (ringM ![0,1,1]).out
#guard (ringM ![0,1,2,1]).out
#guard (ringM ![0,1,1,1,1]).out
#guard !(ringM ![0,1,0,1]).out
#guard !(ringM ![0,4,3,1,3,4]).out
#guard (ringM ![0,399/100,3,1,3,399/100]).out
#guard !(ringM ![0,401/100,3,1,3,401/100]).out
end TetraStereo.Combinatorics.Universal.Mode
