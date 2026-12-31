import TetraStereo.Engine.RingContactOdd
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Fintype.Powerset

/-!
# A final adaptive test for arbitrary finite libraries

Take k-1 moments of distinct positive labels (the zeroth moment is known).
Each support of size ≤ k now supplies at most one candidate. Use one
positive linear measurement to distinguish the finitely many candidates.
After seeing that answer, one more positive linear measurement certifies
its support against competitors of any size.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingContactSequential
open RingContactOdd
variable {n : ℕ}

def powRow (t : V n) (j : ℕ) : V n := fun i => t i ^ j
def On (s : Finset (Fin n)) (v : V n) := ∀ i, i ∉ s → v i = 0

/-- Subtract t(i) times the current moment from the next one. This
eliminates the chosen atom without any division by its weight. -/
theorem eliminate {t : V n} (ht : Function.Injective t) (s : Finset (Fin n))
    (d : V n) (hd : On s d)
    (eq : ∀ j < s.card, meter (powRow t j) d = 0) : d = 0 := by
  induction s using Finset.induction_on generalizing d with
  | empty => exact funext fun i => hd i (by simp)
  | @insert i s hi ih =>
    let w : V n := fun a => (t a - t i) * d a
    have hw : On s w := by
      intro a ha
      by_cases h : a = i
      · simp [w,h]
      · simp [w,hd a (by simp [h,ha])]
    have step (j : ℕ) (hj : j < s.card) : meter (powRow t j) w = 0 := by
      calc
        _ = meter (powRow t (j+1)) d - t i * meter (powRow t j) d := by
          simp only [meter,powRow,w,pow_succ,Finset.mul_sum,← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro a _
          ring
        _ = 0 := by
          rw [eq (j+1) (by rw [Finset.card_insert_of_notMem hi];omega),
              eq j (by rw [Finset.card_insert_of_notMem hi];omega),mul_zero,sub_zero]
    have e := ih w hw step
    have off (a : Fin n) (h : a ≠ i) : d a = 0 :=
      (mul_eq_zero.mp (show (t a - t i) * d a = 0 from congrFun e a)).resolve_left
        (sub_ne_zero.mpr (ht.ne h))
    have total := eq 0 (by rw [Finset.card_insert_of_notMem hi]; omega)
    simp only [meter,powRow,pow_zero,one_mul] at total
    rw [Finset.sum_eq_single i (fun a _ h => off a h) (by simp)] at total
    exact funext fun a => (eq_or_ne a i).elim (fun h => h.symm ▸ total) (off a)

def Slice (t : V n) (k : ℕ) (q : ℕ → ℝ) (p : V n) :=
  Prob p ∧ ∀ j, 0 < j → j < k → meter (powRow t j) p = q j

def Few (k : ℕ) (p : V n) := ∃ s : Finset (Fin n), s.card ≤ k ∧ On s p

theorem known {t p r : V n} {s : Finset (Fin n)} {k : ℕ} {q : ℕ → ℝ}
    (ht : Function.Injective t) (hk : s.card ≤ k)
    (hp : Slice t k q p) (hr : Slice t k q r) (sp : On s p) (sr : On s r) : p = r := by
  apply sub_eq_zero.mp
  apply eliminate ht s
  · intro i h
    simp [sp i h,sr i h]
  intro j h
  have e : meter (powRow t j) p = meter (powRow t j) r := by
    by_cases hj : j = 0
    · simp [hj,meter,powRow,hp.1.2,hr.1.2]
    · have l := Nat.pos_of_ne_zero hj
      exact (hp.2 j l (h.trans_le hk)).trans (hr.2 j l (h.trans_le hk)).symm
  simp only [meter,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr e

def candidates (t : V n) (k : ℕ) (q : ℕ → ℝ) := {p | Slice t k q p ∧ Few k p}

theorem finite {t : V n} (ht : Function.Injective t) (k : ℕ) (q : ℕ → ℝ) :
    (candidates t k q).Finite := by
  let C (s : Finset (Fin n)) := {p | Slice t k q p ∧ s.card ≤ k ∧ On s p}
  have h (s) : (C s).Subsingleton :=
    fun _ hp _ hr => known ht hp.2.1 hp.1 hr.1 hp.2.2 hr.2.2
  apply (Set.finite_iUnion (fun s => (h s).finite)).subset
  rintro p ⟨hp,s,hk,hs⟩
  exact Set.mem_iUnion.mpr ⟨s,hp,hk,hs⟩


/-- A single positive row separates a finite set. Each new coefficient
avoids finitely many forbidden values from pairs of candidates. -/
theorem separate {C : Set (V n)} (h : C.Finite) :
    ∃ a : V n, (∀ i, 0 < a i) ∧ Set.InjOn (meter a) C := by
  classical
  have step (s : Finset (Fin n)) : ∃ a : V n, (∀ i, 0 < a i) ∧
      ∀ p ∈ C, ∀ r ∈ C, meter a p = meter a r → ∀ i ∈ s, p i = r i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 1,fun _ => one_pos,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨a,pos,sep⟩ := ih
      let bad (p r : V n) := (meter a r - meter a p) / (p i - r i)
      have hf : (⋃ p ∈ C, bad p '' C).Finite := h.biUnion (fun p _ => h.image (bad p))
      obtain ⟨b,hb⟩ := hf.bddAbove
      let m := max 0 b + 1
      let z (j : Fin n) := a j + if j = i then m else 0
      have formula (p) : meter z p = meter a p + m * p i := by
        simp [meter,z,add_mul,Finset.sum_add_distrib,ite_mul]
      have hm : 0 < m := by unfold m; linarith [le_max_left (0 : ℝ) b]
      refine ⟨z,fun j => add_pos_of_pos_of_nonneg (pos j) ?_,?_⟩
      · split
        · exact hm.le
        · exact le_rfl
      intro p hp r hr he j hj
      rw [formula,formula] at he
      have eq : p i = r i := by
        by_contra ne
        have ht : bad p r ≤ b := hb (Set.mem_biUnion hp (Set.mem_image_of_mem _ hr))
        have e : bad p r = m := (div_eq_iff (sub_ne_zero.mpr ne)).mpr (by linarith only [he])
        rw [e] at ht
        unfold m at ht
        linarith [le_max_right (0 : ℝ) b]
      rcases Finset.mem_insert.mp hj with rfl|hs
      · exact eq
      · exact sep p hp r hr (by rwa [eq,add_left_inj] at he) j hs
  obtain ⟨a,p,t⟩ := step Finset.univ
  exact ⟨a,p,fun _ hx _ hy e => funext fun i => t _ hx _ hy e i (Finset.mem_univ i)⟩

/-- Coefficients 1 on the nominated support and 2 elsewhere. -/
def test (s : Finset (Fin n)) : V n := fun i => if i ∈ s then 1 else 2

theorem passes (s : Finset (Fin n)) {p : V n} (hp : Prob p) :
    meter (test s) p = 1 ↔ On s p := by
  constructor
  · intro he i hi
    by_contra ne
    have lt : (∑ j, p j) < meter (test s) p := by
      apply Finset.sum_lt_sum
      · intro j _
        unfold test
        split
        · simp
        · linarith only [hp.1 j]
      · exact ⟨i,Finset.mem_univ _,by
          simp only [test,if_neg hi]
          linarith only [lt_of_le_of_ne (hp.1 i) (Ne.symm ne)]⟩
    rw [he,hp.2] at lt
    exact lt_irrefl _ lt
  · intro h
    calc
      _ = ∑ i, p i := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ s
        · simp [test,hi]
        · simp [h i hi]
      _ = 1 := hp.2

/-- q contains only moments numbered 1 to k-1. The separating row a
depends on q. The last row depends on q and the observed value y.
Neither row depends on which compatible law generated those answers. -/
theorem sequential {t : V n} (ht : Function.Injective t) (k : ℕ) (q : ℕ → ℝ) :
    ∃ a : V n, (∀ i, 0 < a i) ∧ ∀ y : ℝ,
      ∃ s : Finset (Fin n), s.card ≤ k ∧
      ∀ p r, Slice t k q p → Few k p → meter a p = y →
        Slice t k q r → meter a r = y → meter (test s) r = meter (test s) p → r = p := by
  classical
  obtain ⟨a,pos,inj⟩ := separate (finite ht k q)
  refine ⟨a,pos,fun y => ?_⟩
  by_cases e : ∃ u ∈ candidates t k q, meter a u = y
  · obtain ⟨u,hu,ey⟩ := e
    obtain ⟨s,hk,su⟩ := hu.2
    refine ⟨s,hk,?_⟩
    intro p r hp fp py hr _ same
    have ep : p = u := inj (show p ∈ candidates t k q from ⟨hp,fp⟩) hu (py.trans ey.symm)
    have sp : On s p := ep.symm ▸ su
    have sr := (passes s hr.1).mp (same.trans ((passes s hp.1).mpr sp))
    exact known ht hk hr hp sr sp
  · refine ⟨∅,by simp,?_⟩
    intro p r hp fp py
    exact (e ⟨p,⟨hp,fp⟩,py⟩).elim

assert_kernel_only eliminate
assert_kernel_only known
assert_kernel_only finite
assert_kernel_only separate
assert_kernel_only passes
assert_kernel_only sequential
end TetraStereo.Engine.RingContactSequential
end
