import TetraStereo.Combinatorics.FourThreshold
import TetraStereo.Combinatorics.FourPopulation

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

variable {n k : ℕ} [NeZero n] {w v : ZMod n → Bool}

abbrev Frame (n : ℕ) := ZMod n × ZMod n × Bool
def frames (n : ℕ) [NeZero n] : Finset (Frame n) := generators n ×ˢ univ ×ˢ univ

def view (u : ZMod n → Bool) (r : Frame n) :=
  if r.2.2 then flip (step r.2.1 r.1 u) else step r.2.1 r.1 u

/-- The set of actual distinct views may be much smaller than the group. -/
def views (u : ZMod n → Bool) := (frames n).image (view u)

theorem views_bound (u : ZMod n → Bool) :
    (views u).card ≤ (generators n).card * n * 2 := by
  apply card_image_le.trans
  simp [frames,ZMod.card,mul_assoc]

theorem has_view : w ∈ views v ↔ ∃ (a : ZMod n) (d : (ZMod n)ˣ),
    w = step a d v ∨ w = flip (step a d v) := by
  rw [views,mem_image]
  constructor
  · rintro ⟨⟨d,a,b⟩,h,rfl⟩
    obtain ⟨r,rfl⟩ := (mem_generators d).mp (mem_product.mp h).1
    refine ⟨a,r,?_⟩
    cases b <;> simp [view]
  rintro ⟨a,d,rfl|rfl⟩
  · exact ⟨(d,a,false),mem_product.mpr ⟨(mem_generators _).mpr ⟨d,rfl⟩,by simp⟩,rfl⟩
  exact ⟨(d,a,true),mem_product.mpr ⟨(mem_generators _).mpr ⟨d,rfl⟩,by simp⟩,rfl⟩

theorem views_sum (f : Scalar n) (u : ZMod n → Bool) :
    ∑ i ∈ frames n, f (view u i) = ∑ d ∈ generators n, pooled f u d := by
  rw [frames,sum_product]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_product,pooled]
  refine sum_congr rfl fun a _ => ?_
  simp [view,add_comm]

theorem view_population (eq : scans k w = scans k v) (small : (views w).card < 2^k) :
    freq (frames n) (view w) = freq (frames n) (view v) := by
  apply population _ small
  intro f hf
  rw [views_sum,views_sum]
  exact unit_pool eq hf

theorem views_exact (small : (views w).card < 2^k) :
    scans k w = scans k v ↔ w ∈ views v := by
  constructor
  · intro eq
    have a : w ∈ views w := has_view.mpr ⟨0,1,Or.inl (by funext i; simp [step])⟩
    unfold views at a ⊢
    rw [← hits,view_population eq small] at a
    exact (hits _ _ _).mp a
  intro mem
  rw [equivalence]
  intro f _ stable
  obtain ⟨a,d,rfl|rfl⟩ := has_view.mp mem
  · exact stable.affine a d _
  rw [stable.blind,stable.affine]

/-- Universal reconstruction of every binary word up to the three unavoidable
    symmetries. An even k with 2^k > n φ(n) suffices. -/
theorem reconstruct (even : Even k) (bound : (generators n).card * n < 2^k) :
    scans k w = scans k v ↔ ∃ (a : ZMod n) (d : (ZMod n)ˣ),
    w = step a d v ∨ w = flip (step a d v) := by
  rw [← parity even,views_exact,has_view]
  rw [pow_succ]
  exact (views_bound _).trans_lt (by omega)

theorem logarithmic (even : Even k) (bound : n*n < 2^k) :
    scans k w = scans k v ↔ w ∈ views v := by
  rw [has_view]
  apply reconstruct even
  have h : (generators n).card ≤ n := by
    simpa only [card_univ,ZMod.card] using
      (card_le_card (filter_subset (fun d : ZMod n => d.val.Coprime n) univ))
  exact (Nat.mul_le_mul_right n h).trans_lt bound

assert_kernel_only reconstruct
assert_kernel_only logarithmic

end
end TetraStereo.Four
