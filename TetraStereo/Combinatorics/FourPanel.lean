import TetraStereo.Combinatorics.FourOrder

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

variable {S : Type} [Fintype S] {h : ℕ}

def cell (r : S → Fin p) (c : S → Fin q) (i : Fin p) (j : Fin q) : Finset S :=
  (univ.filter (fun s => r s = i)).filter (fun s => c s = j)

structure Uniform (r : S → Fin p) (c : S → Fin q) (h : ℕ) : Prop where
  pos : 0 < h
  equal : ∀ i j, (cell r c i j).card = h

def raw (s : S) (w : S → Bool) : ℝ := if w s then 1 else 0

def panel (r : S → Fin p) (c : S → Fin q) (h : ℕ) (w : S → Bool) : Grid p q :=
  fun i j => (∑ s ∈ cell r c i j, raw s w) * (h:ℝ)⁻¹

def observe (r : S → Fin p) (c : S → Fin q) (h : ℕ) (w : S → Bool) :=
  readout (panel r c h w)

def errors (v w : S → Bool) := (univ.filter fun i => v i ≠ w i).card
def mask (r : S → Fin p) (K : Finset (Fin p)) (s : S) : Bool := decide (r s ∈ K)

variable {r : S → Fin p} {c : S → Fin q} {w : S → Bool}

theorem observe_order (r : S → Fin p) (c : S → Fin q) (h : ℕ) :
    FourSite raw (observe r c h) := by
  apply order_four
  exact fun i j => (Order.sum' (cell r c i j) (fun s => Order.point s)).mul (Order.const _)

theorem cell_swap (r : S → Fin p) (c : S → Fin q) (i j) :
    cell r c i j = cell c r j i := by
  ext s
  simp [cell,and_comm]
theorem Uniform.swap (a : Uniform r c h) : Uniform c r h :=
  ⟨a.pos,fun i j => (congrArg Finset.card (cell_swap c r i j)).trans (a.equal _ _)⟩
theorem panel_swap (r : S → Fin p) (c : S → Fin q) (h : ℕ) (w : S → Bool) :
    panel c r h w = tr (panel r c h w) := by
  funext i j
  simp only [panel,tr,cell_swap c r i j]

theorem panel_legal (a : Uniform r c h) (w : S → Bool) : Legal (panel r c h w) := by
  intro i j
  have hp : 0 < (h:ℝ) := by exact_mod_cast a.pos
  have lower : 0 ≤ ∑ s ∈ cell r c i j, raw s w :=
    sum_nonneg fun s _ => by unfold raw; split <;> norm_num
  have upper : (∑ s ∈ cell r c i j, raw s w) ≤ h := by
    simpa [a.equal] using sum_le_sum (s := cell r c i j) fun s _ =>
      (show raw s w ≤ 1 by unfold raw; split <;> norm_num)
  unfold panel
  exact ⟨mul_nonneg lower (by positivity),by rw [← div_eq_mul_inv,div_le_iff₀ hp,one_mul]; exact upper⟩

theorem observe_flip (a : Uniform r c h) (w : S → Bool) :
    observe r c h (fun i => !w i) = observe r c h w := by
  have hp : 0 < (h:ℝ) := by exact_mod_cast a.pos
  have t : panel r c h (fun i => !w i) = rev (panel r c h w) := by
    funext i j
    have f (s : S) : raw s (fun i => !w i) = 1 - raw s w := by
      unfold raw
      cases g : w s <;> norm_num [g]
    simp only [panel,rev,f,sum_sub_distrib,sum_const,nsmul_eq_mul,a.equal,mul_one,
      sub_mul,mul_inv_cancel₀ hp.ne']
  exact (congrArg readout t).trans (readout_rev _)

theorem cell_sum (r : S → Fin p) (c : S → Fin q) (f : S → ℝ) :
    (∑ i, ∑ j, ∑ s ∈ cell r c i j, f s) = ∑ s, f s := by
  unfold cell
  simp only [sum_fiberwise]

theorem loss_eq (a : Uniform r c h) (w : S → Bool) (K : Finset (Fin p)) :
    loss (panel r c h w) K = (errors (mask r K) w:ℝ)/h := by
  have hp : 0 < (h:ℝ) := by exact_mod_cast a.pos
  let f : S → ℝ := fun s => if mask r K s ≠ w s then 1 else 0
  have card : (errors (mask r K) w:ℝ) = ∑ s, f s := by
    simp only [errors,f,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have v (i j) : (∑ s ∈ cell r c i j, f s) * (h:ℝ)⁻¹ =
      panel r c h w i j + (if i ∈ K then 1-2*panel r c h w i j else 0) := by
    by_cases b : i ∈ K
    · have t : (∑ s ∈ cell r c i j, f s) = ∑ s ∈ cell r c i j, (1-raw s w) := by
        refine sum_congr rfl fun s hs => ?_
        have e := (mem_filter.mp (mem_filter.mp hs).1).2
        cases he : w s <;> simp [f,mask,e,b,raw,he]
      rw [t,sum_sub_distrib,sum_const,nsmul_eq_mul,a.equal,if_pos b,panel,sub_mul,mul_one,
        mul_inv_cancel₀ hp.ne']
      ring
    · have t : (∑ s ∈ cell r c i j, f s) = ∑ s ∈ cell r c i j, raw s w := by
        refine sum_congr rfl fun s hs => ?_
        have e := (mem_filter.mp (mem_filter.mp hs).1).2
        cases he : w s <;> simp [f,mask,e,b,raw,he]
      rw [t,if_neg b,add_zero]; rfl
  rw [card,← cell_sum r c,div_eq_mul_inv]
  simp only [sum_mul,v,sum_add_distrib,← ite_sum_zero,sum_sub_distrib,sum_const,
    nsmul_eq_mul,card_univ,Fintype.card_fin,mul_one,← mul_sum]
  rw [← sum_filter]
  simp [loss,mass,row,sum_sub_distrib,← mul_sum]
  ring

theorem near_of_errors (a : Uniform r c h) (K : Finset (Fin p))
    (lo : 0 < K.card) (hi : K.card < p)
    (err : 2*errors (mask r K) w < h*(p+q-2)) : Near (panel r c h w) K := by
  refine ⟨lo,hi,?_⟩
  rw [loss_eq a,limit,div_lt_div_iff₀ (by exact_mod_cast a.pos) (by norm_num)]
  have l : 2 ≤ p+q := by omega
  rw [mul_comm,mul_comm _ (h:ℝ),← Nat.cast_add,← show (↑(2:ℕ):ℝ) = 2 by norm_num,
    ← Nat.cast_sub l]
  exact_mod_cast err

assert_kernel_only observe_order
assert_kernel_only loss_eq

end
end TetraStereo.Four
