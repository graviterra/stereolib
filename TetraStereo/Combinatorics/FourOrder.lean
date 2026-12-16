import TetraStereo.Combinatorics.FourReadout

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

/-- Finite sums of products of at most k raw readings. Indices may repeat.
    The pooled value is released, never the intermediate terms. -/
inductive Order {S W : Type} (site : S → W → ℝ) : ℕ → (W → ℝ) → Prop
| const (c : ℝ) : Order site 0 (fun _ => c)
| point (i : S) : Order site 1 (site i)
| add {k f g} : Order site k f → Order site k g → Order site k (fun w => f w + g w)
| sub {k f g} : Order site k f → Order site k g → Order site k (fun w => f w - g w)
| mul {k l f g} : Order site k f → Order site l g → Order site (k+l) (fun w => f w * g w)
| raise {k l f} : Order site k f → k ≤ l → Order site l f

variable {S W : Type} {site : S → W → ℝ}

theorem Order.sum' {k : ℕ} {ι : Type} (s : Finset ι) {f : ι → W → ℝ}
    (hf : ∀ i, Order site k (f i)) : Order site k (fun w => ∑ i ∈ s, f i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using
      (Order.const (site := site) 0).raise (Nat.zero_le k)
  | @insert a s ha ih => simpa only [sum_insert ha] using (hf a).add ih

/-- Under simultaneous color reversal the leading homogeneous term has
    parity given by its order. Track the cancellation at order four. -/
structure Dual (site : S → W → ℝ) (k : ℕ) (f g : W → ℝ) : Prop where
  a : Order site k f
  b : Order site k g
  d : Order site (k-1) (fun w => f w - (-1:ℝ)^k * g w)

namespace Dual
variable {k l : ℕ} {f g u v : W → ℝ}

theorem times (h : Dual site k f g) (r : Dual site l u v) (hk : 0 < k) (hl : 0 < l) :
    Dual site (k+l) (fun w => f w * u w) (fun w => g w * v w) := by
  refine ⟨h.a.mul r.a,h.b.mul r.b,?_⟩
  have j := ((h.d.mul r.a).raise (show k-1+l ≤ k+l-1 by omega)).add
    (((Order.const ((-1:ℝ)^k)).mul (h.b.mul r.d)).raise (show 0+(k+(l-1)) ≤ k+l-1 by omega))
  convert j using 1
  funext w
  simp only [pow_add]
  ring

theorem square (h : Dual site k f g) (hk : 0 < k) :
    Dual site (k+k) (fun w => f w ^ 2) (fun w => g w ^ 2) := by
  simpa only [sq] using h.times h hk hk

theorem sub (h : Dual site k f g) (r : Dual site k u v) :
    Dual site k (fun w => f w-u w) (fun w => g w-v w) := by
  refine ⟨h.a.sub r.a,h.b.sub r.b,?_⟩
  convert h.d.sub r.d using 1
  funext w
  ring

theorem total {ι : Type} [Fintype ι] {a b : ι → W → ℝ}
    (h : ∀ i, Dual site k (a i) (b i)) :
    Dual site k (fun w => ∑ i, a i w) (fun w => ∑ i, b i w) := by
  refine ⟨Order.sum' univ (fun i => (h i).a),Order.sum' univ (fun i => (h i).b),?_⟩
  simpa only [sum_sub_distrib,← mul_sum] using
    Order.sum' univ (f := fun i w => a i w-(-1:ℝ)^k*b i w) (fun i => (h i).d)
end Dual

def LinearCells (site : S → W → ℝ) (z : W → Grid p q) :=
  ∀ i j, Order site 1 (fun w => z w i j)

variable {z : W → Grid p q}
theorem LinearCells.transpose (h : LinearCells site z) :
    LinearCells site (fun w => tr (z w)) := fun i j => h j i

theorem LinearCells.dual (h : LinearCells site z) (i : Fin p) (j : Fin q) :
    Dual site 1 (fun w => z w i j) (fun w => rev (z w) i j) := by
  refine ⟨h i j, ((Order.const 1).raise (show 0 ≤ 1 by decide)).sub (h i j),?_⟩
  convert (Order.const (site := site) 1) using 1
  funext w
  unfold rev
  ring

theorem LinearCells.rows (h : LinearCells site z) (i : Fin p) :
    Dual site 1 (fun w => row (z w) i) (fun w => row (rev (z w)) i) :=
  Dual.total (h.dual i)

theorem LinearCells.split' (h : LinearCells site z) (i : Fin p) :
    Dual site 2 (fun w => splitMass (z w) i) (fun w => splitMass (rev (z w)) i) :=
  ((h.rows i).square (by decide)).sub
    (Dual.total fun j => (h.dual i j).square (by decide))

theorem LinearCells.denom (h : LinearCells site z) :
    Dual site 3 (fun w => den (z w)) (fun w => den (rev (z w))) :=
  Dual.total fun i => (h.rows i).times (h.split' i) (by decide) (by decide)
theorem LinearCells.numer (h : LinearCells site z) :
    Dual site 4 (fun w => num (z w)) (fun w => num (rev (z w))) :=
  Dual.total fun i => ((h.rows i).square (by decide)).times (h.split' i)
    (by decide) (by decide)

def Both (site : S → W → ℝ) (f : W → ℝ × ℝ) :=
  Order site 4 (fun w => (f w).1) ∧ Order site 4 (fun w => (f w).2)

def FourSite (site : S → W → ℝ) (f : W → Report) :=
  Order site 4 (fun w => (f w).weight) ∧ Order site 4 (fun w => (f w).pairs) ∧
  Both site (fun w => (f w).cubes) ∧ Both site (fun w => (f w).rowD) ∧
  Both site (fun w => (f w).rowN) ∧ Both site (fun w => (f w).colD) ∧
  Both site (fun w => (f w).colN)

theorem order_four (h : LinearCells site z) : FourSite site (fun w => readout (z w)) := by
  have m : Dual site 1 (fun w => mass (z w)) (fun w => mass (rev (z w))) :=
    Dual.total h.rows
  have t := m.a.sub m.b
  have e : Dual site 2 (fun w => energy (z w)) (fun w => energy (rev (z w))) :=
    Dual.total (fun i => (h.rows i).square (by decide))
  have c : Dual site 3 (fun w => cube (z w)) (fun w => cube (rev (z w))) := by
    simpa only [cube,show (3:ℕ) = 2+1 by decide,pow_succ] using
      (Dual.total fun i => ((h.rows i).square (by decide)).times (h.rows i)
        (by decide) (by decide))
  have low (f : Grid p q → ℝ)
      (g : Dual site 3 (fun w => f (z w)) (fun w => f (rev (z w)))) :
      Both site (fun w => pair f (z w)) :=
    ⟨(g.a.add g.b).raise (by decide), t.mul (g.a.sub g.b)⟩
  have high (f : Grid p q → ℝ)
      (g : Dual site 4 (fun w => f (z w)) (fun w => f (rev (z w)))) :
      Both site (fun w => pair f (z w)) := by
    have s : Order site 3 (fun w => f (z w)-f (rev (z w))) := by
      simpa [show (-1:ℝ)^4 = 1 by norm_num] using g.d
    exact ⟨g.a.add g.b,t.mul s⟩
  refine ⟨?_,(e.a.add e.b).raise (by decide),low cube c,low den h.denom,high num h.numer,
    low (fun a => den (tr a)) h.transpose.denom,high (fun a => num (tr a)) h.transpose.numer⟩
  simpa only [readout,sq] using (t.mul t).raise (show 1+1 ≤ 4 by decide)

assert_kernel_only order_four

end
end TetraStereo.Four
