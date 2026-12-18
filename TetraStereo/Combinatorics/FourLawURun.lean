import TetraStereo.Combinatorics.FourLawUWeight

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Anchor
namespace Resolve
open Select
open scoped Classical
variable {n k : ℕ} [NeZero n] {x y : ZMod n → Bool} {f : Scalar n}
variable {r : ℕ} {F : Fin r → Scalar n}

def positions (n : ℕ) := (List.range n).map (fun i : ℕ => (i : ZMod n))

def coords (n : ℕ) : List (Option (ZMod n)) := none :: (positions n).map some

def columns (n : ℕ) : List (Index n) := (coords n).product (coords n)

theorem sites (i : ZMod n) : i ∈ positions n :=
  List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.val_lt,ZMod.natCast_zmod_val i⟩

theorem full (n : ℕ) [NeZero n] : (positions n).toFinset = univ :=
  eq_univ_of_forall (fun i => List.mem_toFinset.mpr (sites i))

theorem once (n : ℕ) [NeZero n] : (positions n).Nodup := by
  apply List.Nodup.map_on _ List.nodup_range
  intro i hi j hj eq
  have e := congrArg ZMod.val eq
  simpa only [ZMod.val_natCast_of_lt (List.mem_range.mp hi),
    ZMod.val_natCast_of_lt (List.mem_range.mp hj)] using e

theorem all (j : Index n) : j ∈ columns n := by
  have e (u : Option (ZMod n)) : u ∈ coords n := by
    cases u <;> simp [coords,sites]
  exact List.mem_product.mpr ⟨e j.1,e j.2⟩

omit [NeZero n] in
theorem size (n : ℕ) : (columns n).length = (n+1)^2 := by
  exact (List.length_product (coords n) (coords n)).trans (by simp [coords,positions,sq])

def check (D : Data n) (k : ℕ) : Oracle n :=
  fun S b => decidePass (columns n) (measured D k S b)

def run (D : Data n) (k : ℕ) := answer (check D k) k (positions n)
def decode (D : Data n) := (weights D).biUnion (run D)

variable [Fact p.Prime] {v : Word p}
theorem correct (hp : Odd p) (v : Word p) :
    Correct v (check (parityCounts 6 v) (ones v).card) :=
  fun S b => tested _ all (matrix_read hp S b) (multiplicity v)

theorem yields (hp : Odd p) (v : Word p) :
    (run (parityCounts 6 v) (ones v).card).Nonempty ↔ Wins v :=
  succeeds (correct hp v) (full p)

theorem truth (hp : Odd p) (v : Word p) :
    run (parityCounts 6 v) (ones v).card ⊆ blocks v :=
  sound (correct hp v) (full p)

assert_kernel_only correct
assert_kernel_only yields

end Resolve
end Anchor
end Spectral

end Law

end
end TetraStereo.Four
