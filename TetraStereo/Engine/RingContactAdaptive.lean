import TetraStereo.Engine.RingContactRatioSwitch

/-!
# An adaptive lower bound for two independently scaled acquisitions

After q=L/R is known, a second ratio X/Y may be selected from all
231 single proton-pair responses. Even allowing pairs not sharing a
proton, it cannot uniquely recover both target laws at a shared q.
The positive reciprocal construction is in RingContactBridge.
-/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
namespace TetraStereo.Engine.RingContactAdaptive
open RingContactAffine RingContactLaw RingContactLine RingContactScale
open RingContactReplay.Alkaloid RingContactExample RingContactRatioSwitch
open RingProtonSignal
noncomputable section

abbrev Contact := Nat × Nat

def hydrogens : List Nat := (List.range 47).filter fun i =>
  match RingStrychnine.atoms[i]? with
  | some .H => true
  | _ => false

def pairs : List Contact := hydrogens.flatMap fun i =>
  (hydrogens.filter (fun j => i < j)).map (fun j => (i,j))

def raw (k : Contact) (i : Row) := signal (geom i) k.1 k.2
def reading (k : Contact) (i : Row) : ℝ := raw k i
def candidates : List Contact := [(24,32),(24,39),(32,39),(34,45)]

theorem complete : hydrogens.length = 22 ∧ pairs.length = 231 ∧ pairs.Nodup := by
  decide +kernel

theorem shortlist : ∀ k ∈ pairs,
    (0 < raw k .a ∧ 0 < raw k .b ∧ 0 < raw k .c ∧ 0 < raw k .d ∧ 0 < raw k .e) ∧
    (13185 * raw k .d < 10000 * raw k .e → k ∈ candidates) ∧
    (144 * raw k .d < 100 * raw k .e → k = (24,39)) := by
  decide +kernel

theorem positive {k} (h : k ∈ pairs) (i : Row) : 0 < reading k i := by
  obtain ⟨p,q,r,s,t⟩ := (shortlist k h).1
  unfold reading
  cases i <;> norm_cast

def axis (q : ℝ) (Y : Row → ℝ) (i : Row) := (L i - q * R i) / Y i

def Both (q : ℝ) (X Y : Row → ℝ) : Prop :=
  OneSide (axis q Y) (normalized X Y) .a .d ∧
  OneSide (axis q Y) (normalized X Y) .c .d

def first (μ : Law Row) := μ.mean L / μ.mean R

theorem view {μ : Law Row} {q : ℝ} {i : Row} {X Y : Row → ℝ}
    (y : ∀ j, 0 < Y j) (p : Positive μ i) (r : Positive μ .d) (ne : i ≠ .d)
    (f : first μ = q) (h : Separate L R X Y μ) :
    OneSide (axis q Y) (normalized X Y) i .d := by
  have side := necessary ((separate_iff reference_pos y _ _ _).mp h) p r ne
  have pos := mean_pos reference_pos μ
  have neg (t : ℝ) : μ.mean R * t < 0 ↔ t < 0 := by
    constructor
    · intro h; exact lt_of_not_ge fun u => h.not_ge (mul_nonneg pos.le u)
    · exact mul_neg_of_pos_of_neg pos
  have times : μ.mean L = q * μ.mean R := (div_eq_iff pos.ne').mp f
  have e (z : Row) : det (normalized (cross L R μ) Y) (normalized X Y) i .d z =
      μ.mean R * det (axis q Y) (normalized X Y) i .d z := by
    simp only [det,normalized,cross,axis,times,div_eq_mul_inv]
    ring
  simp only [OneSide,e, mul_pos_iff_of_pos_left pos, neg] at side
  exact side

theorem turn {μ : Law Row} {X Y : Row → ℝ} (h : Separate L R X Y μ) :
    Separate L R Y X μ := by
  intro ν f g
  exact h ν f (by simpa only [inv_div] using congrArg Inv.inv g)

theorem thresholds :
    25 * L .c > R .c ∧ 13185 * (25*L .d - R .d) < 10000 * (25*L .e - R .e) ∧ 10000 * R .e < 13185 * R .d ∧
    144 * (3*L .d - 2*R .d) < 100 * (3*L .e - 2*R .e) ∧
    100 * R .e < 144 * R .d := by
  unfold L R
  norm_cast
  decide +kernel

def Shared (q : ℝ) : Prop :=
  0 ≤ q ∧ L .a < q*R .a ∧ L .c < q*R .c ∧ q*R .d < L .d

theorem restrict {q : ℝ} {X : Row → ℝ} {k : Contact} (hk : k ∈ pairs) (sq : Shared q)
    (h : Both q X (reading k)) :
    k ∈ candidates ∧ (2 ≤ 3*q → k = (24,39)) := by
  obtain ⟨p,a,c,d⟩ := sq
  have y := positive hk
  have da : axis q (reading k) .a < axis q (reading k) .d :=
    lt_trans (div_neg_of_neg_of_pos (sub_neg.mpr a) (y .a))
      (div_pos (sub_pos.mpr d) (y .d))
  have dc : axis q (reading k) .c < axis q (reading k) .d :=
    lt_trans (div_neg_of_neg_of_pos (sub_neg.mpr c) (y .c))
      (div_pos (sub_pos.mpr d) (y .d))
  have de : axis q (reading k) .e ≤ axis q (reading k) .d := by
    by_contra! bad
    exact one_lower (by intro e; cases e) da dc bad (normalized X (reading k)) h
  have b := (div_le_div_iff₀ (y .e) (y .d)).mp de
  obtain ⟨base,l,r,u,v⟩ := thresholds
  constructor
  · apply (shortlist k hk).2.1
    have hh : 13185 * (L .d - q*R .d) < 10000 * (L .e - q*R .e) := by
      have minq : 1 ≤ 25*q := le_of_mul_le_mul_right (by linarith only [base,c]) (reference_pos .c)
      linarith only [l,mul_nonneg (sub_nonneg.mpr minq) (sub_nonneg.mpr r.le)]
    have z : 13185 * reading k .d < 10000 * reading k .e := by
      apply lt_of_mul_lt_mul_left _ (sub_pos.mpr d).le
      linarith only [b,mul_lt_mul_of_pos_right hh (y .d)]
    unfold reading at z
    exact_mod_cast z
  · intro late
    apply (shortlist k hk).2.2
    have hh : 144 * (L .d - q*R .d) < 100 * (L .e - q*R .e) := by
      linarith only [u,mul_nonneg (sub_nonneg.mpr late) (sub_nonneg.mpr v.le)]
    have z : 144 * reading k .d < 100 * reading k .e := by
      apply lt_of_mul_lt_mul_left _ (sub_pos.mpr d).le
      linarith only [b,mul_lt_mul_of_pos_right hh (y .d)]
    unfold reading at z
    exact_mod_cast z

/-- Oriented test against K3 at the two ends. The second is multiplied by 3. -/
def endArea (late : Bool) (X Y : Row → ℝ) (z : Row) :=
  det (fun i => (if late then 3*L i - 2*R i else L i) / Y i) (normalized X Y) z .d .b

def sameSign (X Y : Row → ℝ) : Prop :=
  (0 ≤ endArea false X Y .a ∧ 0 ≤ endArea true X Y .a ∧
   0 ≤ endArea false X Y .c ∧ 0 ≤ endArea true X Y .c) ∨
  (endArea false X Y .a ≤ 0 ∧ endArea true X Y .a ≤ 0 ∧
   endArea false X Y .c ≤ 0 ∧ endArea true X Y .c ≤ 0)

theorem signs {i j : Contact} (a : i ∈ candidates) (b : j ∈ candidates) :
    sameSign (reading i) (reading j) := by
  simp only [candidates,List.mem_cons,List.not_mem_nil,or_false] at a b
  rcases a with rfl|rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl|rfl <;>
    simp only [sameSign,endArea,normalized,det,L,R,reading,Bool.false_eq_true,
      if_true,if_false] <;> norm_cast <;> decide +kernel

theorem early {q : ℝ} {X Y : Row → ℝ} (t : 0 ≤ q) (u : 3*q ≤ 2)
    (s : sameSign X Y) : ¬ Both q X Y := by
  let F := axis q Y
  let H := normalized X Y
  have eq (i : Row) :
      2 * det F H i .d .b = (2-3*q)*endArea false X Y i + q*endArea true X Y i := by
    simp only [F,H,axis,det,endArea,normalized,div_eq_mul_inv,Bool.false_eq_true,
      if_true,if_false]
    ring
  have together : (0 ≤ det F H .a .d .b ∧ 0 ≤ det F H .c .d .b) ∨
      (det F H .a .d .b ≤ 0 ∧ det F H .c .d .b ≤ 0) := by
    have aa := eq .a
    have cc := eq .c
    rcases s with ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩
    · left
      constructor
      · linarith only [aa,mul_nonneg (sub_nonneg.mpr u) a,mul_nonneg t b]
      · linarith only [cc,mul_nonneg (sub_nonneg.mpr u) c,mul_nonneg t d]
    · right
      constructor
      · linarith only [aa,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr u) a,
          mul_nonpos_of_nonneg_of_nonpos t b]
      · linarith only [cc,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr u) c,
          mul_nonpos_of_nonneg_of_nonpos t d]
  have skew : det F H .a .d .c = -det F H .c .d .a := by unfold det; ring
  change ¬ (OneSide F H .a .d ∧ OneSide F H .c .d)
  rintro ⟨p|p,r|r⟩
  · linarith only [skew,p .c (by intro h; cases h) (by intro h; cases h),
      r .a (by intro h; cases h) (by intro h; cases h)]
  · rcases together with m|m
    · exact (r .b (by intro h; cases h) (by intro h; cases h)).not_ge m.2
    · exact (p .b (by intro h; cases h) (by intro h; cases h)).not_ge m.1
  · rcases together with m|m
    · exact (p .b (by intro h; cases h) (by intro h; cases h)).not_ge m.1
    · exact (r .b (by intro h; cases h) (by intro h; cases h)).not_ge m.2
  · linarith only [skew,p .c (by intro h; cases h) (by intro h; cases h),
      r .a (by intro h; cases h) (by intro h; cases h)]

theorem blocked {q : ℝ} {i j : Contact} (x : i ∈ pairs) (y : j ∈ pairs)
    (m : Shared q) (p : Both q (reading i) (reading j))
    (r : Both q (reading j) (reading i)) : False := by
  obtain ⟨a,b⟩ := restrict x m r
  obtain ⟨c,d⟩ := restrict y m p
  rcases le_total (3*q) 2 with h|h
  · exact early m.1 h (signs a c) p
  · have e : i = j := (b h).trans (d h).symm
    subst i
    have eq : det (axis q (reading j)) (normalized (reading j) (reading j)) .a .d .c = 0 := by
      simp [det,normalized,div_self (positive y .a).ne',div_self (positive y .d).ne',
        div_self (positive y .c).ne']
    rcases p.1 with t|t
    · exact (t .c (by intro u; cases u) (by intro u; cases u)).ne eq.symm
    · exact (t .c (by intro u; cases u) (by intro u; cases u)).ne eq

/-- The contact pair i,j may be chosen *after* seeing q. -/
theorem adaptive {q : ℝ} (m : Shared q) {μ ν : Law Row}
    (a : Positive μ .a) (d : Positive μ .d) (c : Positive ν .c) (e : Positive ν .d)
    (u : first μ = q) (v : first ν = q) {i j : Contact} (x : i ∈ pairs) (y : j ∈ pairs) :
    ¬ (Separate L R (reading i) (reading j) μ ∧ Separate L R (reading i) (reading j) ν) := by
  rintro ⟨p,r⟩
  exact blocked x y m
    ⟨view (positive y) a d (by intro h; cases h) u p,
      view (positive y) c e (by intro h; cases h) v r⟩
    ⟨view (positive x) a d (by intro h; cases h) u (turn p),
      view (positive x) c e (by intro h; cases h) v (turn r)⟩

def fraction (q : ℝ) (i : Row) :=
  (q * R i - L i) / ((L .d - q*R .d) + (q*R i - L i))

theorem realize {q : ℝ} {i : Row} (a : L i < q*R i) (d : q*R .d < L .d) :
    ∃ μ : Law Row, Positive μ i ∧ Positive μ .d ∧ Supported μ (fun j => j = i ∨ j = .d) ∧
      first μ = q ∧ (∀ g, μ.mean g = (1-fraction q i) * g i + fraction q i * g .d) := by
  let U := q*R i - L i
  let V := L .d - q*R .d
  have hu : 0 < U := sub_pos.mpr a
  have hv : 0 < V := sub_pos.mpr d
  have den := add_pos hv hu
  let t := U / (V+U)
  have lo : 0 < t := div_pos hu den
  have hi : t < 1 := (div_lt_one den).mpr (lt_add_of_pos_left U hv)
  let μ := pairLaw i .d t lo.le hi.le
  have ac : Positive μ i := ⟨(0 : Fin 2),sub_pos.mpr hi,rfl⟩
  have dc : Positive μ .d := ⟨(1 : Fin 2),lo,rfl⟩
  refine ⟨μ,ac,dc,?_,?_,?_⟩
  · rintro _ ⟨k,_,rfl⟩
    change (if k = (0 : Fin 2) then i else .d) = i ∨
      (if k = (0 : Fin 2) then i else .d) = .d
    split <;> simp
  · apply (div_eq_iff (mean_pos reference_pos μ).ne').mpr
    have eq : t * (V+U) = U := div_mul_cancel₀ _ den.ne'
    unfold V U at eq
    simp only [μ,mean_pair]
    linarith only [eq]
  · intro g
    exact mean_pair i .d t lo.le hi.le g

def printed : ℝ := ↑((2370 / 3596 : ℚ)^6)

theorem centers : Shared printed ∧
    (↑(31803/1000000 : ℚ) : ℝ) < fraction printed .a ∧ fraction printed .a < (↑(31804/1000000 : ℚ) : ℝ) ∧
    (↑(21158/1000000 : ℚ) : ℝ) < fraction printed .c ∧ fraction printed .c < (↑(21159/1000000 : ℚ) : ℝ) := by
  unfold Shared fraction printed L R
  norm_cast
  decide +kernel

assert_kernel_only complete
assert_kernel_only shortlist
assert_kernel_only positive
assert_kernel_only view
assert_kernel_only turn
assert_kernel_only thresholds
assert_kernel_only restrict
assert_kernel_only signs
assert_kernel_only early
assert_kernel_only blocked
assert_kernel_only adaptive
assert_kernel_only realize
assert_kernel_only centers
end
end TetraStereo.Engine.RingContactAdaptive
