import TetraStereo.Combinatorics.UniversalContactSafeFull
import TetraStereo.Combinatorics.UniversalContactRational

/-!
# Two effects of requiring all fan vertices to remain distinct

Exchanging two equal tips can require their collision, even when both
input poses have distinct sites. In the rational three-tip example
the largest tip parameter is unique. The exact contact threshold
survives the injectivity requirement for every rational lower bound.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan

namespace SafeExchange

def D : Data (Fin 2) Unit where
  xs := [0,1]
  es := [()]
  l := 1
  L := 3
  k := fun _ => 32/25
  i := fun _ => 0
  j := fun _ => 1
  lo := fun _ => 0
  hi := fun _ => 3

private def pose (u v : ℚ) : QSites (Fin 2) :=
  Sum.elim ![![3/5,0,0],![-3/5,0,0],![0,4/5,0]]
    ![![0,0,u],![0,0,v]]

def p := pose (-4/5) (4/5)
def q := pose (4/5) (-4/5)
def clash := pose (4/5) (4/5)

theorem replay :
    (D.pathM p q).out = some true ∧
    (D.fullPathM p q).out = some false ∧
    (D.fullPathM p p).out = some true ∧
    (D.pathM clash clash).out = some true ∧
    (D.fullPathM clash clash).out = none := by
  decide +kernel

theorem exchange :
    realSites p ∈ D.safeRegion ∧ realSites q ∈ D.safeRegion ∧
      JoinedIn D.region (realSites p) (realSites q) ∧
      ¬ JoinedIn D.safeRegion (realSites p) (realSites q) := by
  have listed : D.Listed := ⟨by decide,by intro x; fin_cases x <;> decide⟩
  obtain ⟨⟨_,_,a,b⟩,bad⟩ := (D.fullPathM_false p q).mp replay.2.1
  exact ⟨a,b,((Data.pathM_true listed).mp replay.1).2,bad⟩

assert_kernel_only replay
assert_kernel_only exchange

end SafeExchange

namespace RationalRemote

theorem full_steps (r : ℚ) : ((D r).fullPathM p q).steps = 986 := by
  rw [Data.fullPathM_steps]
  rfl

theorem full_replay :
    ((D (48/25)).fullPathM p q).out = some true ∧
    ((D 2).fullPathM p q).out = some false ∧
    ((D 3).fullPathM p q).out = none := by
  decide +kernel

theorem safe_passes :
    JoinedIn (D (48/25)).safeRegion (realSites p) (realSites q) :=
  (((D _).fullPathM_true p q).mp full_replay.1).2.2

theorem safe_path_iff (r : ℚ) :
    JoinedIn (D r).safeRegion (realSites p) (realSites q) ↔ r ≤ 48/25 := by
  have bare := ((Data.safe_iff (listed _) (valid _)).mp safe_passes).2
  rw [Data.safe_iff (listed r) (valid r),path_iff]
  exact and_iff_left bare

theorem full_classification (r : ℚ) :
    ((D r).fullPathM p q).out =
      if r ≤ 48/25 then some true else if r ≤ 64/25 then some false else none := by
  obtain ⟨a,b⟩ := endpoints r
  split
  · rename_i le
    exact ((D r).fullPathM_true p q).mpr ⟨by decide,valid r,(safe_path_iff r).mpr le⟩
  rename_i bad
  split
  · rename_i le
    exact ((D r).fullPathM_false p q).mpr
      ⟨⟨by decide,valid r,⟨a.mpr le,safe_passes.source_mem.2⟩,
        ⟨b.mpr le,safe_passes.target_mem.2⟩⟩,fun path => bad ((safe_path_iff r).mp path)⟩
  rename_i large
  exact ((D r).fullPathM_none p q).mpr fun h => large (a.mp h.2.2.1.1)

assert_kernel_only full_steps
assert_kernel_only full_replay
assert_kernel_only safe_passes
assert_kernel_only safe_path_iff
assert_kernel_only full_classification

end RationalRemote
end TetraStereo.Combinatorics.Universal.Flip.Fan
