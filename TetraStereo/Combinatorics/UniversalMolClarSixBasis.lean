import TetraStereo.Combinatorics.UniversalMolClarSixChecked

/-! # Exact polynomial recovery with the signed supplementary rows -/
namespace TetraStereo.Clar.Patch50
open Six Stripe Columns MvPolynomial
noncomputable section

theorem spectator_spec : ∀ j, (spectators j).Nodup ∧
    (Sum.inr 12 : Sites Idx) ∉ spectators j ∧ (Sum.inr 19 : Sites Idx) ∉ spectators j ∧
    (spectators j).length = if j.val < 30 then 2 else 4 := by
  simp only [←List.mem_toFinset]
  decide +kernel

theorem supplementary {f g : Form} (hf : Generated G.edge f) (hg : Generated G.edge g)
    (z : ∀ x, eval (pt x) f = eval (pt x) g)
    (extra : ∀ i, testRow bothX (spectators i) f = testRow bothX (spectators i) g) : f = g :=
  recover_rows free_moments (by rw [count]) hf hg z extra

assert_kernel_only spectator_spec
assert_kernel_only supplementary
end
end TetraStereo.Clar.Patch50
