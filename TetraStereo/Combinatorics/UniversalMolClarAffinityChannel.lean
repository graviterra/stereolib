import TetraStereo.Combinatorics.UniversalMolClarAffinityCounts

/-! # Marginalizing arbitrary rank-one product measurements -/
namespace TetraStereo.Clar.Affinity
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F : Site → Z → Bra} {i j : Site}

/-- Physical joint outcome amplitudes of a Bell-coordinate bit string. -/
def channel (F : Site → Z → Bra) (p : Site → Bool) (z : Site → Z) : ℂ :=
  ∏ k, F k (z k) (p k)

def event (i j : Site) (u v : Z) := univ.filter (fun z : Site → Z => z i = u ∧ z j = v)

def part (i j : Site) (u v : Z) (a b : (Site → Z) → ℂ) : ℂ :=
  ∑ z ∈ event i j u v, conj (a z) * b z

private def select (i j : Site) (u v : Z) (k : Site) (w : Z) (r : ℂ) :=
  if k = i then (if w = u then r else 0)
  else if k = j then (if w = v then r else 0) else r

private theorem localize (h : i ≠ j) (u v : Z) (U : Site → Z → ℂ) :
    (∑ z ∈ event i j u v, ∏ k, U k (z k)) =
      ∏ k, ∑ w, select i j u v k w (U k w) := by
  classical
  rw [event,sum_filter,Fintype.prod_sum]
  refine sum_congr rfl fun z _ => ?_
  by_cases a : z i = u
  · by_cases b : z j = v
    · rw [if_pos ⟨a,b⟩]
      refine prod_congr rfl fun k _ => ?_
      by_cases ki : k = i
      · subst k; simp [select,a]
      by_cases kj : k = j
      · subst k; simp [select,b,h.symm]
      simp [select,ki,kj]
    rw [if_neg (fun t => b t.2)]
    exact (prod_eq_zero (mem_univ j) (by simp [select,h.symm,b])).symm
  rw [if_neg (fun t => a t.1)]
  exact (prod_eq_zero (mem_univ i) (by simp [select,a])).symm

def entry (a b : Bra) (r : Quad) : ℂ :=
  (conj (a r.1) * a r.2.2.1) * (conj (b r.2.1) * b r.2.2.2)

theorem part_channel (f : ∀ k, Frame (F k)) (h : i ≠ j) (u v : Z) (p q : Site → Bool) :
    part i j u v (channel F p) (channel F q) =
    if complete i j p q then entry (F i u) (F j v) (key i j p q) else 0 := by
  let U := fun k w => conj (F k w (p k)) * F k w (q k)
  unfold part
  simp only [channel,map_prod,←prod_mul_distrib]
  rw [localize h u v U]
  have outside (k) (a : k ≠ i) (b : k ≠ j) :
      ∑ w, select i j u v k w (U k w) = if p k = q k then 1 else 0 := by
    simpa only [select,a,b,if_false,U] using f k (p k) (q k)
  by_cases c : complete i j p q = true
  · rw [if_pos c]
    have eq (k) : ∑ w, select i j u v k w (U k w) =
        (if k = i then U i u else 1) * (if k = j then U j v else 1) := by
      by_cases a : k = i
      · subst k; simp [select,h]
      by_cases b : k = j
      · subst k; simp [select,h.symm]
      rw [outside _ a b,if_pos ((complete_iff ..).mp c _ a b),if_neg a,if_neg b,mul_one]
    simp only [eq,prod_mul_distrib]
    simp [entry,key,U]
  rw [if_neg c]
  rw [complete_iff] at c
  push Not at c
  obtain ⟨k,a,b,n⟩ := c
  exact prod_eq_zero (mem_univ k) ((outside k a b).trans (if_neg n))

assert_kernel_only part_channel

end
end TetraStereo.Clar.Affinity
