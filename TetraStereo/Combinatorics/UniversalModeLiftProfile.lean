import TetraStereo.Combinatorics.UniversalModeLiftMasks

/-! # Recovering six lags from a pooled distance inventory -/
namespace TetraStereo.Combinatorics.Universal.Mode.Lift.Spatial

noncomputable section

/-- Count every ordered pair once. The zero diagonal does not hit any window. -/
def inventory (p : Frame) (k : Nat) : Nat :=
  total 12 fun d => total 12 fun i =>
    total 18 fun a => total 18 fun b => hit k (observed p i d a b)

def measure (p : Frame) (k : Nat) : Nat :=
  if k = 6 then inventory p k else inventory p k / 2

def measuredProfile (p : Frame) :=
  [measure p 1,measure p 2,measure p 3,measure p 4,measure p 5,measure p 6]

private theorem onePair {p : Frame} {w i d k : Nat} (hp : FitsFrame w p)
    (hi : i < 12) (hd : d < 12) (hk : k ∈ [1,2,3,4,5,6]) :
    (total 18 fun a => total 18 fun b => hit k (observed p i d a b)) =
      if min d (12-d) = k then (delta w i d).toNat else 0 := by
  let z := if min d (12-d) = k then (delta w i d).toNat else 0
  calc
    _ = total 18 (fun a => if a = 2 then
        total 18 (fun b => if b = 2 then z else 0) else 0) := by
      apply total_congr
      intro a ha
      by_cases H : a = 2
      · rw [if_pos H]
        apply total_congr
        intro b hb
        rw [hit_spec hp hi hd ha hb hk]
        by_cases h : b = 2 <;> by_cases m : min d (12-d) = k <;>
          simp [wanted,H,h,m,z]
      · rw [if_neg H]
        calc
          _ = total 18 (fun _ => 0) := by
            apply total_congr
            intro b hb
            rw [hit_spec hp hi hd ha hb hk]
            simp [wanted,H]
          _ = 0 := by decide
    _ = _ := by
      rw [single (by decide : 2 < 18) (fun _ => total 18 (fun b => if b = 2 then z else 0)),
        single (by decide : 2 < 18) (fun _ => z)]

theorem recover {p : Frame} {w k : Nat} (hw : w < 4096) (hp : FitsFrame w p)
    (hk : k ∈ [1,2,3,4,5,6]) : measure p k = lag w k := by
  have a : 0 < k ∧ k ≤ 6 := by simp at hk; omega
  have hb : k < 12 := by omega
  have hc : 12-k < 12 := by omega
  have step : inventory p k =
      total 12 (fun d => if min d (12-d) = k then lag w d else 0) := by
    unfold inventory
    apply total_congr
    intro d hd
    by_cases e : min d (12-d) = k
    · rw [if_pos e,lag_sum hw hd]
      apply total_congr
      intro i hi
      rw [onePair hp hi hd hk,if_pos e]
    · rw [if_neg e]
      calc
        _ = total 12 (fun _ => 0) := by
          apply total_congr
          intro i hi
          rw [onePair hp hi hd hk,if_neg e]
        _ = 0 := by decide
  rw [measure,step]
  by_cases h : k = 6
  · rw [if_pos h]
    refine Eq.trans ?_ (single hb (lag w))
    apply total_congr
    intro d hd
    split_ifs <;> omega
  · have split : (total 12 fun d => if min d (12-d) = k then lag w d else 0) =
        lag w k + lag w (12-k) := by
      refine Eq.trans ?_ (congrArg₂ (· + ·) (single hb (lag w)) (single hc (lag w)))
      dsimp only
      rw [← total_add]
      apply total_congr
      intro d hd
      split_ifs <;> omega
    rw [if_neg h,split,lag_reverse hw a.1 hb]
    omega

theorem profile_from_atoms {p : Frame} {w : Nat} (hw : w < 4096) (hp : FitsFrame w p) :
    measuredProfile p = profile w := by
  unfold measuredProfile profile
  rw [recover hw hp (by decide : 1 ∈ [1,2,3,4,5,6]),
      recover hw hp (by decide : 2 ∈ [1,2,3,4,5,6]),
      recover hw hp (by decide : 3 ∈ [1,2,3,4,5,6]),
      recover hw hp (by decide : 4 ∈ [1,2,3,4,5,6]),
      recover hw hp (by decide : 5 ∈ [1,2,3,4,5,6]),
      recover hw hp (by decide : 6 ∈ [1,2,3,4,5,6])]

assert_kernel_only recover
assert_kernel_only profile_from_atoms
end

end TetraStereo.Combinatorics.Universal.Mode.Lift.Spatial
