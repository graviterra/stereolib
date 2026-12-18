import TetraStereo.Combinatorics.UniversalMolClarSixThirtyThree

/-! # Spectator substitutions on the entire Z kernel

After deleting R12 and R19, R5 and L7 always receive the same
component label on the 78 certificate sides. The same holds for
R14 and L17. We may therefore move both Z spectators to the left
in every row of the kernel, keeping track of the physical sign.
-/
namespace TetraStereo.Clar.Patch50.Alias
open Six Packed Matching Columns Quantum FixedPair MvPolynomial
open scoped Classical
noncomputable section

def replace (x : Sites Idx) :=
  if x = Sum.inr 5 then (Sum.inl 7 : Sites Idx)
  else if x = Sum.inr 14 then Sum.inl 17 else x

def Links (a : Side) := component a (.inr 5) = component a (.inl 7) ∧
  component a (.inr 14) = component a (.inl 17)

instance (a : Side) : Decidable (Links a) := by unfold Links;infer_instance

theorem links : ∀ j, Links (witnesses j).left ∧ Links (witnesses j).right := by
  decide +kernel

theorem same_labels {a : Side} (h : Links a) :
    component a ∘ replace = component a := by
  funext x
  simp only [Function.comp_apply,replace]
  split_ifs with p q
  · rw [p,h.1]
  · rw [q,h.2]
  rfl

variable {k : ℕ} {a : Side} {P Q : Drawing G.edge}

theorem same_side (h : verify G bothX spectators k a = true)
    (l : Links a) (p : (P.val : Route 24) = row 24 5 a.p)
    (q : (Q.val : Route 24) = row 24 5 a.q) (T : List (Sites Idx)) :
    testRow bothX (T.map replace) (dimer P.val * dimer Q.val) =
      testRow bothX T (dimer P.val * dimer Q.val) := by
  simp only [verify,Bool.and_eq_true] at h
  have g : Groups bothX P.val Q.val a.f := by rw [p,q];exact tree_ok h.1.1.2
  rw [Columns.factor P.val Q.val (duo P Q) rfl,column_read P Q two_holes g,
    column_read P Q two_holes g,p,indicator,List.map_map]
  have e := same_labels l
  unfold component at e
  rw [e]
  rfl

theorem same_trade (T : List (Sites Idx)) (j : Fin 39) :
    testRow bothX (T.map replace) (trade j).contrast =
      testRow bothX T (trade j).contrast := by
  have h := pairs_ok j
  simp only [verifyPair,Bool.and_eq_true] at h
  have d := trade_matches j
  have l := trade_legal j
  rw [Quad.contrast,row_sub,row_sub,
    same_side (P := ⟨_,l.p⟩) (Q := ⟨_,l.q⟩) h.1.1 (links j).1
      (funext fun i => (d i).1) (funext fun i => (d i).2.1),
    same_side (P := ⟨_,l.r⟩) (Q := ⟨_,l.s⟩) h.1.2 (links j).2
      (funext fun i => (d i).2.2.1) (funext fun i => (d i).2.2.2)]

theorem kernel_alias {f : Form} (g : Generated G.edge f)
    (z : ∀ x, eval (pt x) f = 0) (T : List (Sites Idx)) :
    testRow bothX (T.map replace) f = testRow bothX T f := by
  obtain ⟨a,rfl⟩ := kernel_coordinates g z
  rw [kernelForm,row_expansion,row_expansion]
  simp only [same_trade]

assert_kernel_only links
assert_kernel_only kernel_alias
end
end TetraStereo.Clar.Patch50.Alias
