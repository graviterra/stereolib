import TetraStereo.Combinatorics.UniversalMolClarSpectralQudits

/-! # Inertia without a restriction on the local dimensions

A differing matrix entry always survives a restriction to at most
two levels per site. That restriction cannot raise either rank
budget and preserves silence on each measured skew support.
-/
namespace TetraStereo.Clar.Quantum.Spectral
open Finset Inertia Letter Matrix
open scoped Classical ComplexConjugate ComplexOrder Matrix
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J] {G : J → Type*} [∀ j, Fintype (G j)]
  {d i n : ℕ} {M P N : ArrayOp G}

def SkewBelow (d : ℕ) (P N : ArrayOp G) :=
  Measures (levels G fun S => S.card < d) P N

theorem SkewBelow.symm (e : SkewBelow d P N) : SkewBelow d N P := Measures.symm e

theorem restrict_levels (p : P.PosSemidef) (n : N.PosSemidef) (ne : P ≠ N)
    (e : SkewBelow d P N) :
    ∃ X Y : Operator J, X.PosSemidef ∧ Y.PosSemidef ∧ X ≠ Y ∧ Below d X Y ∧
      X.rank ≤ P.rank ∧ (reMatrix X).rank ≤ (reMatrix P).rank := by
  obtain ⟨A,a⟩ := positive_factor p
  obtain ⟨B,b⟩ := positive_factor n
  rw [a,b,Ne,density_eq_iff] at ne
  rw [SkewBelow,a,b,measures_levels] at e
  obtain ⟨x,h⟩ := Function.ne_iff.mp ne
  obtain ⟨y,g⟩ := Function.ne_iff.mp h
  let f (j : J) (v : Bool) := if v then y j else x j
  let V := Ranks.product (Ranks.extract f)
  refine ⟨_,_,density_pos (encode V A),density_pos (encode V B),?_,?_,density_rank_le _,?_⟩
  · intro eq
    have u := congrFun (congrFun (density_eq_iff.mp eq) (fun _ => false)) (fun _ => true)
    simp only [V,gram,Ranks.extract_row,f,Bool.false_eq_true,if_false,if_true] at u
    exact g u
  · intro w hw
    rw [mom_density,mom_density]
    exact e.rows f w hw
  · have lim : Ranks.Budget A P.rank (reMatrix P).rank := (budget_iff _ _ _).mpr
      ⟨density_rank_le _,by rw [← a]⟩
    exact ((budget_iff _ _ _).mp (lim.encoded (Ranks.product_real (Ranks.extract_real f)))).2

theorem levels_below (p : P.PosSemidef) (n : N.PosSemidef) (ne : P ≠ N)
    (hd : 1 ≤ d) (e : SkewBelow d P N) :
    2^(d-1) ≤ P.rank ∧ realFloor d ≤ (reMatrix P).rank := by
  obtain ⟨X,Y,x,y,u,g,a,b⟩ := restrict_levels p n ne e
  exact ⟨(rank_below x y u hd g).trans a,(part_below x y u hd g).trans b⟩

theorem levels_inertia (h : M.IsHermitian) (nz : M ≠ 0) (hd : 1 ≤ d)
    (miss : ∀ O, levels G (fun S => S.card < d) O → (M * O).trace = 0) :
    2^(d-1) ≤ positiveCount h ∧ 2^(d-1) ≤ negativeCount h := by
  obtain ⟨A,B,e⟩ := spectral_split h
  have n : density A ≠ density B := fun a => nz (e.trans (sub_eq_zero.mpr a))
  have g : SkewBelow d (density A) (density B) := by
    intro O o
    have z := miss O o
    rwa [e,sub_mul,Matrix.trace_sub,sub_eq_zero] at z
  exact ⟨(levels_below (density_pos A) (density_pos B) n hd g).1.trans (density_rank_le _),
    (levels_below (density_pos B) (density_pos A) n.symm hd g.symm).1.trans (density_rank_le _)⟩

theorem prices_inertia (h : M.IsHermitian) (nz : M ≠ 0) (hd : 1 ≤ d)
    (miss : ∀ O, prices G (2*Fintype.card J + (d-1)) O → (M * O).trace = 0) :
    2^(d-1) ≤ positiveCount h ∧ 2^(d-1) ≤ negativeCount h := by
  apply levels_inertia h nz hd
  rintro _ ⟨S,l,W,w,rfl⟩
  let p (j : J) := 2 + if j ∈ S then 1 else 0
  apply miss
  refine ⟨p,?_,W,?_,rfl⟩
  · have bound : ∑ j, p j = 2*Fintype.card J + S.card := by
      simp [p,sum_add_distrib,mul_comm]
    rw [bound]
    omega
  intro j
  by_cases a : j ∈ S
  · exact .inr (.inr ⟨by simp [p,a],by simpa only [a] using w j⟩)
  exact .inr (.inl ⟨by simp [p,a],by simpa only [a] using w j⟩)

assert_kernel_only restrict_levels
assert_kernel_only levels_below
assert_kernel_only levels_inertia
assert_kernel_only prices_inertia
end
end TetraStereo.Clar.Quantum.Spectral
