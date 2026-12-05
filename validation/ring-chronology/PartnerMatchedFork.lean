import PartnerSortedContexts

/-! The direct halogen wins the competition with the opposite substitution
behind oxygen when the two partner cuts have the same additional children. -/
namespace PartnerMatchedFork
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingRationalLigand
open PartnerPendantKeys PartnerSortedContexts
open private stack from TetraStereo.Engine.RingRationalLigand

def fork (n : Nat) (direct ether : ℚ) (extra : List Table) : Table :=
  stack 6 (profile (n+1) direct :: stack 8 [profile (n+2) ether] :: extra)

/-- A terminal substitution in the shorter branch wins even if the longer
branch changes in the opposite direction. The latter may end in any label. -/
theorem wins (n : Nat) (heavy light etherA etherB : ℚ)
    (order : compareRule1aValue heavy light = .gt) (distinct : heavy ≠ light)
    (extra : List Table) :
    FirstGreater heavy (n+2) (fork n heavy etherA extra) (fork n light etherB extra) := by
  obtain ⟨xs,hs,len,form⟩ := common_rows (n+2)
  have pre (z : ℚ) : (profile (n+2) z).take (n+1) = xs.take (n+1) := by
    rw [form,List.take_append_of_le_length (by omega)]
  apply (halo_pair (n+1) heavy light order distinct).parent
  simp only [List.map_cons,stack_take,pre]
  exact List.Perm.refl _

theorem halogen_placements (n : Nat) (extra : List Table) :
    FirstGreater 35 (n+2) (fork n 35 9 extra) (fork n 17 17 extra) ∧
    FirstGreater 17 (n+2) (fork n 17 17 extra) (fork n 9 35 extra) :=
  ⟨wins n _ _ _ _ (by decide) (by decide) extra,wins n _ _ _ _ (by decide) (by decide) extra⟩

end PartnerMatchedFork
assert_kernel_only PartnerMatchedFork.halogen_placements
