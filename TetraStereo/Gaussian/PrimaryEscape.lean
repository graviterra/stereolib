import TetraStereo.Gaussian.PrimaryBudget

/-!
# Graviterra — escape to long primary blocks

At length j over degree d, the exact contrast against the generic
action in the class of budget certificates is min(a,h/(d j)).
For a fixed finite budget, profiles of generic mass zero can therefore
approach the generic action uniformly over all output arities and probes.
This obstructs any uniform stability statement for the residual mass
under the same observations that stably recover each finite weight.
-/

noncomputable section
namespace Graviterra.Primary.Law
variable {ι : Type*} (d : ι → ℕ) (p : ι) (k : ℕ)

def Admissible (a h : ℕ) (g : ℝ) (f : ι → ℕ → ℝ) :=
  ∃ c : ι → ℝ, (∀ q, 0 ≤ c q) ∧ (∀ s : Finset ι, ∑ q ∈ s, c q ≤ h) ∧
    ∀ q j, |f q j - g| ≤ clipped a (d q) j (c q)

theorem companion_zero : (companion p k).weights.generic = 0 := by
  classical
  simp [companion,Weights.of_law,Weights.generic,Weights.mass]

theorem companion_mean (g : ℝ) (f : ι → ℕ → ℝ) :
    (companion p k).mean g f = f p k := by
  classical
  rw [mean,companion_zero,zero_mul,zero_add]
  simp [companion,Weights.of_law,ite_mul]

theorem contrast {a h : ℕ} {g : ℝ} {f : ι → ℕ → ℝ}
    (ok : Admissible d a h g f) :
    |(companion p k).mean g f - g| ≤ clipped a (d p) k h := by
  classical
  obtain ⟨c,_,cost,b⟩ := ok
  have e : c p ≤ (h:ℝ) := by simpa using cost {p}
  rw [companion_mean]
  exact (b p k).trans (min_le_min le_rfl (div_le_div_of_nonneg_right e (by positivity)))

theorem contrast_attained (a h : ℕ) :
    ∃ f, Admissible d a h 0 f ∧ (companion p k).mean 0 f = clipped a (d p) k h := by
  classical
  let c : ι → ℝ := fun q => if q = p then h else 0
  have nonneg (q : ι) : 0 ≤ c q := by dsimp [c]; split <;> positivity
  refine ⟨fun q j => clipped a (d q) j (c q),⟨c,nonneg,?_,?_⟩,?_⟩
  · intro s
    simp only [c,Finset.sum_ite_eq']
    split <;> first | exact le_rfl | positivity
  · intro q j
    rw [sub_zero,abs_of_nonneg (clipped_nonneg _ _ _ (nonneg q))]
  rw [companion_mean]
  simp [c]

theorem full_iff (hd : 0 < d p) (a h : ℕ) :
    (∃ f, Admissible d a h 0 f ∧ (companion p k).mean 0 f = a) ↔
      a * d p * (k+1) ≤ h := by
  have b : (a:ℝ) ≤ h / ((d p:ℝ) * ((k:ℝ)+1)) ↔ a * d p * (k+1) ≤ h := by
    rw [le_div_iff₀ (by positivity),← mul_assoc]
    exact_mod_cast Iff.rfl
  constructor
  · rintro ⟨f,ok,e⟩
    have v := contrast d p k ok
    rw [e,sub_zero,abs_of_nonneg (Nat.cast_nonneg _)] at v
    exact b.mp (v.trans (min_le_right _ _))
  intro hcost
  obtain ⟨f,ok,e⟩ := contrast_attained d p k a h
  exact ⟨f,ok,e.trans (min_eq_left (b.mpr hcost))⟩

theorem escape (hd : 0 < d p) (h : ℕ) {ε : ℝ} (pos : 0 < ε) :
    ∃ D : Law ι, D.weights.generic = 0 ∧
      ∀ a g f, Admissible d a h g f → |D.mean g f - g| < ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((h:ℝ)/ε)
  have one : (1:ℝ) ≤ d p := by exact_mod_cast hd
  have large : (h:ℝ)/ε < d p * ((n:ℝ)+1) :=
    (hn.trans (lt_add_one _)).trans_le (le_mul_of_one_le_left (by positivity) one)
  have lt : (h:ℝ) / ((d p:ℝ) * ((n:ℝ)+1)) < ε := by
    rw [div_lt_iff₀ (by positivity),mul_comm]
    exact (div_lt_iff₀ pos).mp large
  refine ⟨companion p n,companion_zero p n,?_⟩
  intro a g f ok
  exact (contrast d p n ok).trans_lt (lt_of_le_of_lt (min_le_right _ _) lt)

end Graviterra.Primary.Law

#print axioms Graviterra.Primary.Law.companion_mean
#print axioms Graviterra.Primary.Law.contrast
#print axioms Graviterra.Primary.Law.contrast_attained
#print axioms Graviterra.Primary.Law.full_iff
#print axioms Graviterra.Primary.Law.escape
