import TetraStereo.Combinatorics.UniversalMolClarSpectralParity

/-! # Simultaneous attainment of both ranks and both signs

The Pauli-table obstructions give normalized density matrices.
Conjugation fixes them for even d and exchanges them for odd d,
accounting for the parity dependence of the sharp real-part rank.
-/
namespace TetraStereo.Clar.Quantum.Spectral
open Finset Inertia Letter Matrix
open scoped Classical ComplexConjugate ComplexOrder Matrix
noncomputable section

variable {H : Type*} {J : Type*} [Fintype J] [DecidableEq J] {d i j : ℕ}

def bar (M : Matrix H H ℂ) := M.map (starRingEnd ℂ)

theorem bar_eq_iff {M : Matrix H H ℂ} : bar M = M ↔ IsReal M :=
  ⟨fun h => Matrix.ext_iff.mpr h,fun h => Matrix.ext h⟩

theorem rank_real [Fintype H] {M : Matrix H H ℂ} (h : IsReal M) :
    (reMatrix M).rank = M.rank := by
  rw [← rank_map_field (algebraMap ℝ ℂ)]
  have e : (reMatrix M).map (algebraMap ℝ ℂ) = M := by
    ext x y
    exact Complex.conj_eq_iff_re.mp (h x y)
  rw [e]

theorem bar_scaled {A : Ens (Spin J) i} {B : Ens (Spin J) j}
    (e : Ranks.reflect (table A) = table B) (c : ℂ) :
    bar (density (scale c A)) = density (scale c B) := by
  rw [← Ranks.table_conjugate,tomography] at e
  ext x y
  have g := congrFun (congrFun e y) x
  rw [Ranks.gram_bar] at g
  change conj (gram (scale c A) y x) = gram (scale c B) y x
  rw [state_scale,state_scale,scaled,scaled,map_mul,Complex.conj_ofReal,g]

def Pair (d : ℕ) (p : Word J → Prop) (P N : Operator J) :=
  State P ∧ State N ∧ P ≠ N ∧ Measures (paulis p) P N ∧
  P.rank ≤ 2^(d-1) ∧ N.rank ≤ 2^(d-1) ∧
  bar P = (if Even d then P else N) ∧ bar N = (if Even d then N else P)

theorem normalized_pair {p : Word J → Prop} (h : Ranks.Pair d p)
    (z : p (fun _ => one)) : ∃ P N, Pair d p P N := by
  obtain ⟨T,U,t,u,n,e,a,b⟩ := h
  obtain ⟨A,rfl⟩ := (Quantum.rank_iff _).mp t
  obtain ⟨B,rfl⟩ := (Quantum.rank_iff _).mp u
  have q := congrArg Complex.ofReal (e _ z)
  rw [moments,moments,matrix_one] at q
  obtain ⟨c,_,m,k,ne⟩ := normalize_two A B q (mt tomography.mpr n)
  have same : Measures (paulis p) (density A) (density B) := by
    rw [measures_paulis _ _ _ (density_pos A).isHermitian (density_pos B).isHermitian,
      mom_density,mom_density]
    exact e
  refine ⟨_,_,(state_iff _).mpr m,(state_iff _).mpr k,mt density_eq_iff.mp ne,same.rescale c,
    density_rank_le _,density_rank_le _,?_⟩
  by_cases g : Even d
  · rw [if_pos g,if_pos g]
    rw [if_pos g] at a b
    exact ⟨bar_scaled a c,bar_scaled b c⟩
  rw [if_neg g,if_neg g]
  rw [if_neg g] at a b
  exact ⟨bar_scaled a c,bar_scaled b c⟩

variable {p : Word J → Prop} {P N : Operator J}

theorem Pair.reversed (h : Pair d p P N) : Pair d p N P := by
  obtain ⟨a,b,n,e,t,u,f,g⟩ := h
  exact ⟨b,a,n.symm,e.symm,u,t,g,f⟩

theorem Pair.part_le (h : Pair d p P N) (hd : 1 ≤ d) :
    (reMatrix P).rank ≤ realFloor d := by
  obtain ⟨a,_,_,_,t,_,f,_⟩ := h
  rw [realFloor]
  split
  next g =>
    rw [if_pos g] at f
    rw [rank_real (bar_eq_iff.mp f)]
    exact t
  refine (rank_realPart_upper a.1).trans ?_
  conv_rhs => rw [← Nat.sub_add_cancel (show 1 ≤ d from hd),pow_succ,mul_comm]
  exact Nat.mul_le_mul_left 2 t

/-- One pair attains all four rank bounds and both signed counts. -/
def Sharp (d : ℕ) (p : Word J → Prop) (P N : Operator J) :=
  Pair d p P N ∧ P.rank = 2^(d-1) ∧ N.rank = 2^(d-1) ∧
  (reMatrix P).rank = realFloor d ∧ (reMatrix N).rank = realFloor d ∧
  ∃ h : (P-N).IsHermitian, positiveCount h = 2^(d-1) ∧ negativeCount h = 2^(d-1)

theorem sharp_pair (hd : 1 ≤ d) (h : Ranks.Pair d p)
    (early : ∀ w, (yset w).card < d → p w) : ∃ P N, Sharp d p P N := by
  obtain ⟨P,N,u⟩ := normalized_pair h (early _ (by simp [yset];omega))
  have v := u
  obtain ⟨a,b,ne,g,t,q,_⟩ := v
  have e : Below d P N := by
    rw [measures_paulis _ _ _ a.1.isHermitian b.1.isHermitian] at g
    exact fun w hw => g w (early w hw)
  obtain ⟨l,r,x,y⟩ := budget_below a.1 b.1 ne hd e
  have signs := signed_below a.1 b.1 ne hd e
  have z := a.1.isHermitian.sub b.1.isHermitian
  exact ⟨P,N,u,t.antisymm l,q.antisymm r,(u.part_le hd).antisymm x,
    (u.reversed.part_le hd).antisymm y,z,
    ((positive_le z rfl b.1).trans t).antisymm signs.1,
    ((negative_le z rfl a.1).trans q).antisymm signs.2⟩

variable {k r t : ℕ}

theorem sharp_cost (hd : 1 ≤ d) (le : d ≤ k) :
    ∃ P N, Sharp d (Ranks.Quiet k d) P N :=
  sharp_pair hd (Ranks.quiet_pair le) (fun _ l => Or.inr l)

theorem sharp_support {S : Finset (Fin k)} (ne : S ≠ ∅) :
    ∃ P N, Sharp S.card (fun w => yset w ≠ S) P N :=
  sharp_pair (card_pos.mpr (nonempty_iff_ne_empty.mpr ne)) (Ranks.missing_pair S ne)
    (fun _ l e => l.ne (congrArg Finset.card e))

/-- The sharp single logarithm for an unrestricted complex target. -/
theorem complex_count (lt : t < k) (r : ℕ) :
    Complete (paulis (fun w : Word (Fin k) => (yset w).card ≤ t)) (fun M => M.rank ≤ r) ↔
      r < 2^t := by
  constructor
  · intro h
    by_contra! ge
    obtain ⟨P,N,u,_,_,_,_,_⟩ := sharp_cost (show 1 ≤ t+1 by omega) lt
    obtain ⟨p,n,ne,m,a,_⟩ := u
    apply ne
    apply h _ _ p n (a.trans ge)
    rintro _ ⟨w,b,rfl⟩
    exact m _ ⟨w,.inr (Nat.lt_succ_of_le b),rfl⟩
  intro le P N p n a m
  by_contra ne
  rw [measures_paulis _ _ _ p.1.isHermitian n.1.isHermitian] at m
  exact le.not_ge ((rank_below p.1 n.1 ne (show 1 ≤ t+1 by omega) (fun w l => m w (Nat.le_of_lt_succ l))).trans a)

assert_kernel_only rank_real
assert_kernel_only normalized_pair
assert_kernel_only sharp_pair
assert_kernel_only sharp_cost
assert_kernel_only sharp_support
assert_kernel_only complex_count
end
end TetraStereo.Clar.Quantum.Spectral
