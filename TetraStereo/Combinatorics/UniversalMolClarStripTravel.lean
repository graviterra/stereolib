import TetraStereo.Combinatorics.UniversalMolClarStripPayments

/-! # The height gained between entry and exit

The covering circulation enters a region once and leaves once.
Sum the internal height calibration against its arc counts.
Each unit of cost buys three internal steps, with the difference
of the exit and entry heights giving the remaining steps.
-/
namespace TetraStereo.Clar.Hex.Strip
open Finset Equiv Dual
open scoped Classical
noncomputable section
variable {I K : Type*} [Fintype I] [Fintype K] {E : I → I → Prop} {P : Perm I}
  {q : K → Perm I} {a : Chart E} {B : Finset Point} {S : K → Finset (Face B)}
  {m : Edge E → ℕ} {i : K} {u : Face B → ℤ}

def Scale (a : Chart E) (P : Perm I) (u : Face B → ℤ) :=
  ∀ e, (net a B).s e ≠ none → (net a B).t e ≠ none →
    3 * price P e = 1 + drop (net a B) u e

theorem weighted {p : Edge E → Prop} {x : Edge E}
    (h : ∀ e, rate m p e = if e = x then 1 else 0) (f : Edge E → ℤ) :
    ∑ e, rate m p e * f e = f x := by simp [h]

theorem count_start (D : Net (Edge E) (Face B)) (m : Edge E → ℕ) (U : Finset (Face B)) :
    ∑ f ∈ U, mass m (atFace D f) = ∑ e, if D.s e ∈ U then (m e : ℤ) else 0 := by
  unfold mass
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  by_cases h : D.s e ∈ U
  · rw [sum_eq_single_of_mem _ h,if_pos h]
    · simp [atFace]
    · intro f _ n;simp [atFace,Ne.symm n]
  · rw [if_neg h]
    exact sum_eq_zero fun f hf => by
      have g : D.s e ≠ f := fun x => h (x.symm ▸ hf)
      simp [atFace,g]

theorem travel (D : Net (Edge E) (Face B)) (U : Finset (Face B))
    (bal : Balanced D m) (s : ∀ e, PairIn D U e → 3 * price P e = 1 + drop D u e) :
    ∑ f ∈ U, mass m (atFace D f) =
      3 * (∑ e, if PairIn D U e then (m e : ℤ) * price P e else 0) +
      fare m (Out D U) + (∑ e, rate m (Out D U) e * u (D.s e)) -
      (∑ e, rate m (Into D U) e * u (D.t e)) := by
  let v (f) := if f ∈ U then u f else 0
  rw [count_start]
  suffices h : (∑ e, if D.s e ∈ U then (m e : ℤ) else 0) =
      3 * (∑ e, if PairIn D U e then (m e : ℤ) * price P e else 0) +
      fare m (Out D U) + (∑ e, rate m (Out D U) e * u (D.s e)) -
      (∑ e, rate m (Into D U) e * u (D.t e)) - mass m (drop D v) by
    rwa [bal,sub_zero] at h
  simp only [mass,fare,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  by_cases left : D.s e ∈ U
  · by_cases right : D.t e ∈ U
    · have h := s e ⟨left,right⟩
      simp only [drop] at h
      simp [rate,PairIn,Out,Into,drop,v,left,right]
      linear_combination -(m e : ℤ) * h
    · simp [rate,PairIn,Out,Into,drop,v,left,right]
  by_cases right : D.t e ∈ U <;> simp [rate,PairIn,Out,Into,drop,v,left,right]

theorem Family.gain (W : Family a P q S) (G : Solid a B) (M : Optimal a B P K m)
    (scale : Scale a P u) (i : K) :
    ∃ r s, Moves P (q i) r ∧ Moves P (q i) s ∧
      ((S i).card : ℤ) ≤ 3 * ((children a S i).card : ℤ) + 1 +
        u ((W.reg i).first r) - u ((W.reg i).last s) := by
  let D := net a B
  let H := W.reg i
  have pay := (W.paid G M).1 i
  obtain ⟨e,he,ex⟩ := unique_charge pay
  obtain ⟨d,hd,en⟩ := unique_charge ((fare_balance D M.bal (S i)).symm.trans pay)
  obtain ⟨r,a1⟩ := (H.leaves e).mp he
  obtain ⟨s,a2⟩ := (H.enters d).mp hd
  refine ⟨_,_,r,s,?_⟩
  have first : H.first (R e) = D.s e := congrArg D.s (ext_edge rfl a1)
  have last : H.last (R d) = D.t d := congrArg D.t (ext_edge rfl a2)
  rw [first,last]
  have cal (x) (h : PairIn D (S i) x) : 3 * price P x = 1 + drop D u x :=
    scale x (fun k => H.out (k ▸ h.1)) (fun k => H.out (k ▸ h.2))
  have low : ((S i).card : ℤ) ≤ ∑ f ∈ S i, mass m (atFace D f) := by
    calc
      _ = ∑ _f ∈ S i, (1:ℤ) := by simp
      _ ≤ _ := sum_le_sum fun f h => M.cov f
        (fun k => H.out ((show f = none from k) ▸ h))
  rw [travel D _ M.bal cal,weighted ex (fun x => u (D.s x)),weighted en (fun x => u (D.t x))] at low
  have cost := W.internal_cost G M i
  unfold D at *
  omega

assert_kernel_only Family.gain
end
end TetraStereo.Clar.Hex.Strip
