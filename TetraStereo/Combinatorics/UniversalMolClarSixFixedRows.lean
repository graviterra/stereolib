import TetraStereo.Combinatorics.UniversalMolClarSixFixedRelations

/-! # Physical response of all XXZZ moments at R12 and R19 -/
namespace TetraStereo.Clar.Patch50.FixedPair
open Finset Six Packed Matching Columns Quantum
open scoped Classical
noncomputable section

theorem indicator_two (r : Sites Idx → Sites Idx) (x y : Sites Idx) :
    indicator r [x,y] = decide (r x = r y) := by
  by_cases h : r x = r y <;> simp [indicator,oddLabels,h]

theorem side_pair {k : ℕ} {a : Side} {P Q : Drawing G.edge}
    (h : verify G bothX spectators k a = true)
    (p : (P.val : Route 24) = row 24 5 a.p)
    (q : (Q.val : Route 24) = row 24 5 a.q) (x y : Sites Idx) :
    testRow bothX [x,y] (dimer P.val * dimer Q.val) =
      (2:ℂ)^k * (together a x y : ℂ) := by
  simp only [verify,Bool.and_eq_true,beq_iff_eq] at h
  have g : Groups bothX P.val Q.val a.f := by rw [p,q];exact tree_ok h.1.1.2
  rw [Columns.factor P.val Q.val (duo P Q) rfl,column_read P Q two_holes g,p,h.1.2,
    indicator_two,together,component]
  simp

theorem pair_row (j : Fin 39) (x y : Sites Idx) :
    testRow bothX [x,y] (trade j).contrast = gain j * (diff j x y : ℂ) := by
  have h := pairs_ok j
  simp only [verifyPair,Bool.and_eq_true] at h
  have d := trade_matches j
  have l := trade_legal j
  rw [Quad.contrast,row_sub,
    side_pair (P := ⟨_,l.p⟩) (Q := ⟨_,l.q⟩) h.1.1
      (funext fun i => (d i).1) (funext fun i => (d i).2.1),
    side_pair (P := ⟨_,l.r⟩) (Q := ⟨_,l.s⟩) h.1.2
      (funext fun i => (d i).2.2.1) (funext fun i => (d i).2.2.2),
    diff,Int.cast_sub,gain,mul_sub]

def Valid (x y : Sites Idx) := [x,y].Nodup ∧
  Sum.inr 12 ∉ [x,y] ∧ Sum.inr 19 ∉ [x,y]

def pairWord (x y : Sites Idx) := observation 12 19 [x,y]
def sign (x y : Sites Idx) := spectatorSign [x,y]

variable {x y : Sites Idx}

theorem sign_ne (valid : Valid x y) : sign x y ≠ 0 := by
  rw [sign,←sign_z valid.1]
  exact gaugeSign_ne _

theorem pair_delta (valid : Valid x y) (j : Fin 39) :
    sign x y * (trade j).delta (pairWord x y) = multiplier j * (diff j x y : ℂ) := by
  obtain ⟨nd,a,b⟩ := valid
  have g := trade_legal j
  have r := row_difference (invariant_of_drawn g.drawn) (invariant_of_drawn g.swap.drawn)
    (trade_overlap j).same cut_sites (by decide) nd a b
  rw [Quad.interference,row_mul,pair_row,←mul_assoc] at r
  exact r.symm

assert_kernel_only pair_delta
end
end TetraStereo.Clar.Patch50.FixedPair
