import TetraStereo.Combinatorics.FourLawQCensus

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Anchor
open Select
open scoped Classical
variable {n k : ℕ} [NeZero n] {x y : ZMod n → Bool} {f : Scalar n}

abbrev Mount (n : ℕ) := Dir n × ZMod n

def place (x : ZMod n → Bool) (m : Mount n) := step m.2 m.1 x

def slide (u : Mount n) : Equiv.Perm (Mount n) :=
  Equiv.prodCongr (Equiv.mulRight u.1) (gridPerm u.2 u.1)

omit [NeZero n] in
theorem change (u m : Mount n) (x : ZMod n → Bool) :
    place (place x u) m = place x (slide u m) := by
  funext j
  change x (u.2 + (m.2+j*m.1.val)*u.1.val) =
    x (u.2+m.2*u.1.val+j*(m.1*u.1).val)
  rw [Units.val_mul,add_mul,mul_assoc,add_assoc]

omit [NeZero n] in
theorem cost (h : Order raw k f) (u : Mount n) :
    Order raw k (fun w => f (place w u)) := by
  induction h with
  | const => exact .const _
  | point i => exact .point (u.2+i*u.1.val)
  | add _ _ a b => exact a.add b
  | sub _ _ a b => exact a.sub b
  | mul _ _ a b => exact a.mul b
  | raise _ le a => exact a.raise le

def total (f : Scalar n) (x : ZMod n → Bool) := ∑ u, f (place x u)

theorem total_eq (h : Tie6 x y) (o : Order raw 6 f) : total f x = total f y := by
  apply Spacing.oriented (by decide) h.same h.ub h.eq
    (Order.sum' (f := fun u w => f (place w u)) _ (cost o))
  intro a d w
  change ∑ u, f (place (place w (d,a)) u) = _
  simp_rw [change]
  exact Equiv.sum_comp (slide (d,a)) (fun u => f (place w u))

def printed (x : ZMod n → Bool) := univ.image (place x)
def blocks (x : ZMod n → Bool) := (printed x).filter (fun w => w 0 = true)

theorem blocks_spec : y ∈ blocks x ↔ (∃ m, place x m = y) ∧ y 0 = true := by
  simp [blocks,printed]

theorem block_view (h : y ∈ blocks x) : y ∈ views x := by
  obtain ⟨⟨m,rfl⟩,_⟩ := blocks_spec.mp h
  exact has_view.mpr ⟨m.2,m.1,.inl rfl⟩

theorem block_wt (h : y ∈ blocks x) : wt y = wt x := by
  obtain ⟨⟨m,rfl⟩,_⟩ := blocks_spec.mp h
  exact wt_step _ _ _

assert_kernel_only total_eq

end Anchor
end Spectral

end Law

end
end TetraStereo.Four
