import TetraStereo.Combinatorics.UniversalHingePalette
import TetraStereo.Combinatorics.UniversalHingeChainSharp

/-!
# A sharp worst-case length ratio for subdivisions

The finite block labels certify the graph decomposition. Each block
admits four colours, or the more general separating five-colour maps.
A pair of parallel paths is enough for sharpness.
-/
namespace TetraStereo.Combinatorics.Universal.Hinge
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

open Palette
variable {I : Type}

def Blocks [DecidableEq I] (E : List (Piece I)) :=
  ∃ tag : I → I, (∀ e ∈ E, tag e.a = tag e.b) ∧
    ∀ k, Separates (E.filter fun e => tag e.a = k)

def Paths (q : ℕ) (R : ℚ) (E : List (Piece I)) :=
  ∀ e ∈ E, ∃ xs : List ℚ, e.net = Net.chain xs ∧ q ≤ xs.length ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ R

variable [DecidableEq I] {E : List (Piece I)}

theorem subdivision [Fintype I] {q : ℕ} {R : ℚ} (hq : 2 ≤ q) (hr : 1 ≤ R)
    (small : R < 2*(q:ℚ)-1) (blocks : Blocks E) (paths : Paths q R E) :
    ∃ p, Built E p := by
  obtain ⟨tag,same,colors⟩ := blocks
  let t := ((R:ℝ)+1)/2
  have ht : 0 < t := by unfold t; linarith [show (1:ℝ) ≤ R by exact_mod_cast hr]
  have room (e) (m : e ∈ E) : Room t e.net := by
    obtain ⟨xs,eq,hm,b⟩ := paths e m
    rw [eq]
    exact chain_room xs q R hq hm b small
  have each (k : I) := prototype ht (colors k)
    (fun e m => room e (List.mem_filter.mp m).1)
  choose y hy using each
  apply (assembly_iff (E:=E) (fun e m => (room e m).1)).mp
  refine ⟨fun i => y (tag i) i,fun e m => ?_⟩
  dsimp only
  rw [← same e m]
  exact hy (tag e.a) e (List.mem_filter.mpr ⟨m,by simp⟩)

/-- Universality over all finite labelled networks carrying block certificates. -/
def Guaranteed (q : ℕ) (R : ℚ) :=
  ∀ (n : ℕ) (L : List (Piece (Fin n))), Blocks L → Paths q R L → ∃ p, Built L p

theorem sharp (q : ℕ) (R : ℚ) (hq : 2 ≤ q) (hr : 1 ≤ R) :
    Guaranteed q R ↔ R < 2*(q:ℚ)-1 := by
  refine ⟨fun g => ?_,fun small _ _ => subdivision hq hr small⟩
  let X := List.replicate q (1:ℚ)
  let Y := R :: List.replicate (q-1) (1:ℚ)
  let edge := fun xs => Piece.mk (0 : Fin 2) 1 (Net.chain xs)
  have blk : Blocks [edge X,edge Y] := by
    refine ⟨fun _ => 0,by simp,fun k => four (c:=fun i => Fin.castLE (by decide : 2 ≤ 4) i) ?_⟩
    intro e m
    have mem := (List.mem_filter.mp m).1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> exact (by decide : (0 : Fin 4) ≠ 1)
  have xn : q ≤ X.length := by simp [X]
  have yn : q ≤ Y.length := by simp [Y]; omega
  have xb : ∀ x ∈ X, 1 ≤ x ∧ x ≤ R := by
    intro x e
    rw [List.eq_of_mem_replicate e]
    exact ⟨le_rfl,hr⟩
  have yb : ∀ x ∈ Y, 1 ≤ x ∧ x ≤ R := by
    intro x e
    rcases List.mem_cons.mp e with rfl|e
    · exact ⟨hr,le_rfl⟩
    rw [List.eq_of_mem_replicate e]
    exact ⟨le_rfl,hr⟩
  obtain ⟨p,b⟩ := g _ _ blk (by
    intro e m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact ⟨X,rfl,xn,xb⟩
    exact ⟨Y,rfl,yn,yb⟩)
  have hi := ((fits_chain X (hq.trans xn) (fun x m => zero_lt_one.trans_le (xb x m).1) _).mp
    (b.feasible (edge X) (by simp))).2
  have lo := ((fits_chain Y (hq.trans yn) (fun x m => zero_lt_one.trans_le (yb x m).1) _).mp
    (b.feasible (edge Y) (by simp))).1
  change (chainLow Y : ℝ) < ‖p 0-p 1‖ at lo
  change ‖p 0-p 1‖ < (X.sum : ℝ) at hi
  have bound : chainLow Y < X.sum := by exact_mod_cast lo.trans hi
  have top : R ≤ longest Y := le_max_left _ _
  have s : Y.sum = R+((q:ℚ)-1) := by simp [Y,List.sum_replicate,Nat.cast_sub (by omega : 1 ≤ q)]
  have u : X.sum = q := by simp [X,List.sum_replicate]
  linarith [show 2*longest Y-Y.sum ≤ chainLow Y from
    le_max_right _ _]

assert_kernel_only subdivision
assert_kernel_only sharp
end
end TetraStereo.Combinatorics.Universal.Hinge
