import TetraStereo.Combinatorics.UniversalModeLiftCoordinates
import TetraStereo.Combinatorics.UniversalModeLiftAdaptive

/-! # Real atomic frames and a uniform perturbation bound -/
namespace TetraStereo.Combinatorics.Universal.Mode.Lift.Spatial

abbrev Frame := Nat → Nat → Point ℝ

noncomputable def flip (s : Bool) (p : Point ℝ) : Point ℝ := ⟨p.x,p.y,if s then -p.z else p.z⟩

def bit (w i : Nat) := w.testBit i
def delta (w i d : Nat) := bit w i ^^ bit w ((i+d)%12)

noncomputable def ideal (w : Nat) : Frame := fun i a => flip (bit w i) (site i a)

/-- Independent errors, at most 0.000100 Å per Cartesian coordinate. -/
def FitsFrame (w : Nat) (p : Frame) : Prop :=
  ∀ i a, i < 12 → a < 18 → Close 100 (p i a) (ideal w i a)

theorem exact_frame (w : Nat) : FitsFrame w (ideal w) := by
  intro i a _ _
  norm_num [Close]

noncomputable def ds (a b : Point ℝ) : ℝ :=
  (a.x-b.x)^2 + (a.y-b.y)^2 + (a.z-b.z)^2

noncomputable def observed (p : Frame) (i d a b : Nat) :=
  ds (p i a) (p ((i+d)%12) b)

theorem spin_add (i d : Nat) (p : Point ℝ) : spin (i+d) p = spin i (spin d p) := by
  induction i with
  | zero => simp [spin]
  | succ i ih => rw [Nat.succ_add,spin,ih,spin]

private theorem third (p : Point ℝ) : spin 3 p = ⟨p.y,-p.x,p.z⟩ := by
  have hv : v ^ 3 = 3*v := by rw [pow_succ,v_sq]
  simp only [spin,rot,Point.mk.injEq]
  refine ⟨?_,?_,trivial⟩ <;> ring_nf <;> rw [hv,v_sq] <;> ring

theorem spin_cycle (p : Point ℝ) : spin 12 p = p := by
  change spin (3+(3+(3+3))) p = p
  rw [spin_add,spin_add,spin_add,third,third,third,third]
  simp

theorem spin_mod (n : Nat) (p : Point ℝ) : spin (n%12) p = spin n p := by
  have aux (a k : Nat) : spin (a+12*k) p = spin a p := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,spin_add,spin_cycle,ih]
  exact (aux (n%12) (n/12)).symm.trans (by rw [Nat.mod_add_div])

theorem ds_spin (n : Nat) (p q : Point ℝ) : ds (spin n p) (spin n q) = ds p q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [spin,spin,← ih]
    unfold ds rot
    ring_nf
    rw [v_sq]
    ring

theorem flip_spin (n : Nat) (s : Bool) (p : Point ℝ) :
    flip s (spin n p) = spin n (flip s p) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [spin,spin,← ih]; rfl

theorem reduce (w i d a b : Nat) :
    observed (ideal w) i d a b =
      ds (site 0 a) (flip (delta w i d) (site d b)) := by
  simp only [observed,ideal,site,spin_mod,spin_add,flip_spin,ds_spin]
  rw [spin,← flip_spin,← flip_spin]
  unfold delta
  cases bit w i <;> cases bit w ((i+d)%12) <;> simp [ds,flip] <;> ring

theorem Close.flipBoth {x y : Point ℝ} {r : ℝ} (b : Close r x y) (s : Bool) :
    Close r (flip s x) (flip s y) := by
  cases s
  · exact b
  · exact ⟨b.1,b.2.1,by simpa [flip,neg_add_eq_sub,abs_sub_comm] using
        (show |y.z-x.z| ≤ r by rw [abs_sub_comm];exact b.2.2)⟩

theorem Small.flipped {x : Point ℝ} (b : Small x) (s : Bool) : Small (flip s x) := by
  cases s <;> simpa [Small,flip] using b

private theorem axis {a b c d : ℝ}
    (ha : |a-c| ≤ 100) (hb : |b-d| ≤ 100)
    (hc : |c| ≤ 16000001) (hd : |d| ≤ 16000001) :
    |(a-b)^2 - (c-d)^2| ≤ 13000000000 := by
  rw [abs_le] at ha hb hc hd
  have h1 : |(a-b)-(c-d)| ≤ 200 := by rw [abs_le];constructor <;> linarith
  have h2 : |(a-b)+(c-d)| ≤ 65000000 := by rw [abs_le];constructor <;> linarith
  rw [sq_sub_sq,abs_mul]
  exact (mul_le_mul h2 h1 (abs_nonneg _) (by norm_num)).trans (by norm_num)

private theorem perturb {a b c d : Point ℝ}
    (ha : Close 100 a c) (hb : Close 100 b d)
    (hc : (|c.x| ≤ 16000001 ∧ |c.y| ≤ 16000001 ∧ |c.z| ≤ 16000001))
    (hd : |d.x| ≤ 16000001 ∧ |d.y| ≤ 16000001 ∧ |d.z| ≤ 16000001) :
    |ds a b - ds c d| ≤ 39000000000 := by
  have x := abs_le.mp (axis ha.1 hb.1 hc.1 hd.1)
  have y := abs_le.mp (axis ha.2.1 hb.2.1 hc.2.1 hd.2.1)
  have z := abs_le.mp (axis ha.2.2 hb.2.2 hc.2.2 hd.2.2)
  unfold ds
  rw [abs_le]
  constructor <;> linarith

def distI (d a b : Nat) (s : Bool) : ℤ :=
  let p := ticks 0 a
  let q := ticks d b
  (p.x-q.x)^2 + (p.y-q.y)^2 + (p.z-(if s then -q.z else q.z))^2

private theorem approxAxis {a b c d : ℝ} (ha : |a-c| ≤ 1) (hb : |b-d| ≤ 1)
    (hc : |c| ≤ 16000000) (hd : |d| ≤ 16000000) :
    |(a-b)^2 - (c-d)^2| ≤ 130000000 := by
  rw [abs_le] at ha hb hc hd
  have h1 : |(a-b)-(c-d)| ≤ 2 := by rw [abs_le];constructor <;> linarith
  have h2 : |(a-b)+(c-d)| ≤ 65000000 := by rw [abs_le];constructor <;> linarith
  rw [sq_sub_sq,abs_mul]
  exact (mul_le_mul h2 h1 (abs_nonneg _) (by norm_num)).trans (by norm_num)

private theorem small_frame {i a : Nat} (w : Nat) (hi : i < 12) (ha : a < 18) :
    |(ideal w i a).x| ≤ 16000001 ∧ |(ideal w i a).y| ≤ 16000001 ∧
      |(ideal w i a).z| ≤ 16000001 := by
  have b := (certified hi ha).1.flipBoth (bit w i)
  have c := (certified hi ha).2.flipped (bit w i)
  have aux {x y : ℝ} (h : |x-y| ≤ 1) (h' : |y| ≤ 16000000) : |x| ≤ 16000001 := by
    rw [abs_le] at h h' ⊢
    constructor <;> linarith
  exact ⟨aux b.1 c.1,aux b.2.1 c.2.1,aux b.2.2 c.2.2⟩

theorem distance_error {p : Frame} {w i d a b : Nat} (hp : FitsFrame w p)
    (hi : i < 12) (hd : d < 12) (ha : a < 18) (hb : b < 18) :
    |observed p i d a b - distI d a b (delta w i d)| ≤ 40000000000 := by
  have hj : (i+d)%12 < 12 := Nat.mod_lt _ (by decide)
  have h := perturb (hp i a hi ha) (hp _ b hj hb)
    (small_frame w hi ha) (small_frame w hj hb)
  change |observed p i d a b - observed (ideal w) i d a b| ≤ _ at h
  rw [reduce] at h
  let s := delta w i d
  have eq : (distI d a b s : ℝ) =
      ds (castP (ticks 0 a)) (flip s (castP (ticks d b))) := by
    cases s <;> simp [distI,ds,castP,flip]
  obtain ⟨A,C⟩ := certified (by decide : 0 < 12) ha
  have B := (certified hd hb).1.flipBoth s
  have D := (certified hd hb).2.flipped s
  have x := abs_le.mp (approxAxis A.1 B.1 C.1 D.1)
  have y := abs_le.mp (approxAxis A.2.1 B.2.1 C.2.1 D.2.1)
  have z := abs_le.mp (approxAxis A.2.2 B.2.2 C.2.2 D.2.2)
  rw [eq,abs_le]
  rw [abs_le] at h
  unfold ds at h ⊢
  dsimp [s] at *
  constructor <;> linarith only [h,x,y,z]

assert_kernel_only exact_frame
assert_kernel_only reduce
assert_kernel_only distance_error

end TetraStereo.Combinatorics.Universal.Mode.Lift.Spatial
