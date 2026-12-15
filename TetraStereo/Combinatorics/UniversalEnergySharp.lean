import TetraStereo.Combinatorics.UniversalEnergyPackingBound

/-!
# Sharpness of the bound for centre sequences

Take 2N consecutive integer points with open balls of radius one.
Adjacent balls overlap, but two steps along the row is already too
far. A packing contains at most one point from each consecutive pair.
Hence N is the packing number and 2N−1 is the minimum number of links
between endpoint centres. This counts centre links. A general curve in
the open neighborhood can traverse the row in one straight segment.
-/

namespace TetraStereo.Combinatorics.Universal.Energy

open Set

def integerRow (N : ℕ) : Set ℝ := range (fun i : Fin (2*N) => (i.val : ℝ))

private theorem integer_link (a b : ℕ) :
    dist (a : ℝ) (b : ℝ) < 2*1 ↔ a ≤ b+1 ∧ b ≤ a+1 := by
  rw [Real.dist_eq,mul_one,abs_lt]
  constructor
  · rintro ⟨h₁,h₂⟩
    have h : a < b+2 := by exact_mod_cast (show (a : ℝ) < b+2 by linarith)
    have h' : b < a+2 := by exact_mod_cast (show (b : ℝ) < a+2 by linarith)
    omega
  · rintro ⟨h₁,h₂⟩
    have h : (a : ℝ) ≤ b+1 := by exact_mod_cast h₁
    have h' : (b : ℝ) ≤ a+1 := by exact_mod_cast h₂
    constructor <;> linarith

theorem integerRow_packing (N : ℕ) :
    Packing (integerRow N) 1 N ∧ ¬ Packing (integerRow N) 1 (N+1) := by
  constructor
  · refine ⟨fun i => ((2*i.val : ℕ) : ℝ),fun i => ⟨⟨2*i.val,by omega⟩,rfl⟩,?_⟩
    intro i j hne
    apply le_of_not_gt
    intro h
    have := (integer_link _ _).mp h
    omega
  · rintro ⟨p,hp,hd⟩
    have index (i : Fin (N+1)) : ∃ a : Fin (2*N), (a.val : ℝ) = p i := hp i
    choose a ha using index
    let f : Fin (N+1) → Fin N := fun i => ⟨(a i).val / 2,by have := (a i).isLt; omega⟩
    have hinj : Function.Injective f := by
      intro i j heq
      have h : (a i).val / 2 = (a j).val / 2 := congrArg Fin.val heq
      by_contra hne
      apply (hd i j hne).not_gt
      rw [← ha i,← ha j,integer_link]
      omega
    have h := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_fin,Fintype.card_fin] at h
    exact Nat.not_succ_le_self _ h

theorem integerRow_centres {N : ℕ} (hN : 0 < N) (n : ℕ) :
    (∃ p, Centres (integerRow N) 1 0 ((2*N-1 : ℕ) : ℝ) n p) ↔ 2*N-1 ≤ n := by
  constructor
  · rintro ⟨p,h0,hn,hp,hd⟩
    have reach (i : Fin (n+1)) (a : ℕ) (ha : p i = a) : a ≤ i.val := by
      induction i using Fin.induction generalizing a with
      | zero =>
        rw [h0] at ha
        exact Nat.le_zero.mpr (by exact_mod_cast ha.symm)
      | succ i ih =>
        obtain ⟨b,hb⟩ := hp i.castSucc
        have hprev := ih b.val hb.symm
        have hstep := hd i
        change (b.val : ℝ) = p i.castSucc at hb
        rw [← hb,ha,integer_link] at hstep
        exact hstep.2.trans (Nat.succ_le_succ hprev)
    exact reach (Fin.last n) _ hn
  · intro hn
    refine ⟨fun i => ((min i.val (2*N-1) : ℕ) : ℝ),by simp,?_,?_,?_⟩
    · simp only [Fin.val_last,min_eq_right hn]
    · intro i
      exact ⟨⟨min i.val (2*N-1),by omega⟩,rfl⟩
    · intro i
      apply (integer_link _ _).mpr
      simp only [Fin.val_castSucc,Fin.val_succ]
      omega

/-- The strict upper bound of `short_centres` is attained for each
positive packing number, with one fewer link than twice that number. -/
theorem packing_sharp (N : ℕ) (hN : 0 < N) :
    ∃ (K : Set ℝ) (x y : ℝ), IsCompact K ∧ x ∈ K ∧ y ∈ K ∧
      Packing K 1 N ∧ ¬ Packing K 1 (N+1) ∧
      JoinedIn {z | ∃ w ∈ K, dist z w < 1} x y ∧
      ∀ n : ℕ, (∃ p, Centres K 1 x y n p) ↔ 2*N-1 ≤ n := by
  obtain ⟨p,hp⟩ := (integerRow_centres hN (2*N-1)).mpr le_rfl
  have joined := (hp.chain zero_lt_one).joinedIn
  obtain ⟨h0,hn,hk,_⟩ := hp
  exact ⟨integerRow N,0,((2*N-1 : ℕ) : ℝ),(finite_range _).isCompact,
    h0 ▸ hk 0,hn ▸ hk (Fin.last _),(integerRow_packing N).1,(integerRow_packing N).2,
    joined,integerRow_centres hN⟩

assert_kernel_only integerRow_packing
assert_kernel_only integerRow_centres
assert_kernel_only packing_sharp

end TetraStereo.Combinatorics.Universal.Energy
