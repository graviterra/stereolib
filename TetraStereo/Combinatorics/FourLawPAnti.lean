import TetraStereo.Combinatorics.FourLawPTransfer

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
variable {n : ℕ} [NeZero n]
variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {k l : ℕ}

namespace Witness
variable {H : Type} [AddCommGroup H] [Fintype H]

theorem triple_null (z : G → ℤ) (t : G) (h : ∀ i, z (t+i) = -z i)
    (a b c : G) : ∑ u, block z [a,b,c] u = 0 := by
  have e := Equiv.sum_comp (Equiv.addLeft t) (block z [a,b,c])
  have f (u) : block z [a,b,c] ((Equiv.addLeft t) u) = -block z [a,b,c] u := by
    change block z [a,b,c] (t+u) = _
    simp only [block,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,add_assoc,h]
    ring
  simp_rw [f,sum_neg_distrib] at e
  omega

theorem reflection (z : G → ℤ) (t : G) (h : ∀ i, z (t+i) = -z i) (L : List G)
    (hl : L.length ≤ 3) : ∑ u, block z L u = ∑ u, block (fun i => z (-i)) L u := by
  match L with
  | [] => simp [block]
  | [i] =>
    let e := (Equiv.neg G).trans (Equiv.addRight (-i-i))
    refine Fintype.sum_equiv e _ _ fun a => ?_
    have hi : -(e a+i) = a+i := by change -(-a + (-i-i) + i) = _;abel
    simp only [block,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,hi]
  | [i,j] =>
    let e := (Equiv.neg G).trans (Equiv.addRight (-i-j))
    refine Fintype.sum_equiv e _ _ fun a => ?_
    have hi : -(e a+i) = a+j := by change -(-a + (-i-j) + i) = _;abel
    have hj : -(e a+j) = a+i := by change -(-a + (-i-j) + j) = _;abel
    simp only [block,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,hi,hj,mul_comm]
  | [i,j,l] =>
    rw [triple_null z t h,triple_null _ (-t) (by intro a; simp only [neg_add_rev,neg_neg,add_comm (-a) t,h])]
  | _::_::_::_::_ => simp at hl;omega

theorem anti_collision (hn : 4 ≤ n) (even : Even n) : Collision (ZMod n) 3 := by
  obtain ⟨m,hm⟩ := even
  let t : ZMod n := m
  have tt : t+t = 0 := by unfold t; rw [← Nat.cast_add,← hm,ZMod.natCast_self]
  haveI : Fact (1<n) := ⟨by omega⟩
  have nt : t ≠ 0 := by
    intro e
    have h := congrArg ZMod.val e
    unfold t at h
    rw [ZMod.val_natCast_of_lt (by omega : m < n),ZMod.val_zero] at h
    omega
  have two : (1:ZMod n) + 1 ≠ 0 := by
    rw [show (1:ZMod n) + 1 = ↑(2 : ℕ) by norm_num,Ne,ZMod.natCast_eq_zero_iff]
    exact fun e => by have := Nat.le_of_dvd (by decide : 0 < 2) e;omega
  have n1 : t ≠ 1 := fun h => two (by rwa [h] at tt)
  have t1 : 1+t ≠ 0 := by
    intro e
    have h := congrArg (· + t) e
    dsimp only at h
    rw [add_assoc,tt,add_zero,zero_add] at h
    exact n1 h.symm
  let f : ZMod n → ℤ := fun i => if i = 0 then 1 else if i = 1 then 2 else 0
  let z : ZMod n → ℤ := fun i => f i - f (i+t)
  have anti (i) : z (t+i) = -z i := by
    unfold z
    rw [add_comm t i,add_assoc,tt,add_zero,neg_sub]
  refine ⟨data z,data (fun i => z (-i)),data_rat _,data_rat _,?_,data_diff ?_⟩
  · intro L hl
    have eq := reflection z t anti (L.map Prod.fst) (by rwa [List.length_map])
    simpa [block,data,Int.cast_sum,Int.cast_list_prod,List.map_map,Function.comp_def]
      using congrArg (Int.cast (R := ℂ)) eq
  have z0 : z 0 = 1 := by simp [z,f,nt,n1]
  have z1 : z 1 = 2 := by simp [z,f,t1,nt]
  intro a
  by_cases ha : a = 0
  · refine ⟨-1,?_⟩
    rw [ha,zero_add,neg_neg,z1]
    have h : (-1:ZMod n) ≠ 1 := fun e => two (by nth_rw 1 [← e];exact neg_add_cancel _)
    simp only [z,f,neg_ne_zero.mpr one_ne_zero,h,↓reduceIte]
    split_ifs <;> omega
  refine ⟨0,?_⟩
  rw [neg_zero,z0,add_zero]
  by_cases h : a = 1
  · rw [h,z1];decide
  simp only [z,f,ha,h,↓reduceIte]
  split_ifs <;> omega

assert_kernel_only anti_collision

end Witness

end Spectral

end Law

end
end TetraStereo.Four
