import TetraStereo.Combinatorics.UniversalChoiceAdamOpposite

/-!
# Completion of the entire squared-distance table

The twelve bond measurements and eighteen local dot products control
all forty-five unordered pairs of the ten-site framework. The fifteen
pairs beyond two steps split into twelve bridgehead–secondary pairs
and three opposite secondary pairs. The proof uses just the three
adjacent transpositions of bridgehead labels.
-/

namespace TetraStereo.Combinatorics.Universal.Choice.Adam

open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {δ η : ℝ} {p q r s x y z u v w : V}

omit [InnerProductSpace ℝ V] in
theorem bond_exact : Bond 0 p x ↔ ‖x-p‖^2 = 1 := by
  simp [Bond,sub_eq_zero]

theorem angle_exact : Angle 0 p x y ↔ ⟪x-p,y-p⟫_ℝ = -1/3 := by
  simp [Angle,add_eq_zero_iff_eq_neg,neg_div]

theorem Star.swapFirst (h : Star η p x y z) : Star η p y x z :=
  ⟨h.xy.flip,h.yz,h.xz⟩

theorem Star.swapLast (h : Star η p x y z) : Star η p x z y :=
  ⟨h.xz,h.xy,h.yz.flip⟩

theorem Local.swapPQ (h : Local δ η p q r s x y z u v w) :
    Local δ η q p r s x u v y z w :=
  ⟨h.pq.flip,h.qr,h.qs,h.pr,h.ps,h.rs,h.fq,h.fp,h.fr.swapFirst,h.fs.swapFirst⟩

theorem Local.swapQR (h : Local δ η p q r s x y z u v w) :
    Local δ η p r q s y x z u w v :=
  ⟨h.pr,h.pq,h.ps,h.qr.flip,h.rs,h.qs,h.fp.swapFirst,h.fr,h.fq,h.fs.swapLast⟩

theorem Local.swapRS (h : Local δ η p q r s x y z u v w) :
    Local δ η p q s r x z y v u w :=
  ⟨h.pq,h.ps,h.pr,h.qs,h.qr,h.rs.flip,h.fp.swapLast,h.fq.swapLast,h.fs,h.fr⟩

def Spans (T : V → V → Prop) (x y z : V) := T x y ∧ T x z ∧ T y z

def TwoStep (T : V → V → Prop) (p q r s x y z u v w : V) :=
  T p q ∧ T p r ∧ T p s ∧ T q r ∧ T q s ∧ T r s ∧
  Spans T x y z ∧ Spans T x u v ∧ Spans T y u w ∧ Spans T z v w

def Hidden (A B : V → V → Prop) (p q r s x y z u v w : V) :=
  (A p u ∧ A p v ∧ A p w) ∧ (A q y ∧ A q z ∧ A q w) ∧
  (A r x ∧ A r z ∧ A r v) ∧ (A s x ∧ A s y ∧ A s u) ∧
  B x w ∧ B y v ∧ B z u

theorem Star.spans (h : Star η p x y z) (a : Bond δ p x) (b : Bond δ p y)
    (c : Bond δ p z) :
    Spans (fun i j => |‖i-j‖^2 - 8/3| ≤ 2*δ + 2*η) x y z :=
  ⟨h.xy.span a b,h.xz.span a c,h.yz.span b c⟩

theorem Local.twoStep (h : Local δ η p q r s x y z u v w) :
    TwoStep (fun i j => |‖i-j‖^2 - 8/3| ≤ 2*δ + 2*η) p q r s x y z u v w :=
  ⟨h.pq.span,h.pr.span,h.ps.span,h.qr.span,h.qs.span,h.rs.span,
   h.fp.spans h.pq.left h.pr.left h.ps.left,h.fq.spans h.pq.right h.qr.left h.qs.left,
   h.fr.spans h.pr.right h.qr.right h.rs.left,h.fs.spans h.ps.right h.qs.right h.rs.right⟩

theorem Local.three (h : Local δ η p q r s x y z u v w) :
    Across δ η p u ∧ Across δ η p v ∧ Across δ η p w :=
  ⟨h.across,h.swapRS.across,h.swapQR.swapRS.across⟩

theorem Local.hidden (h : Local δ η p q r s x y z u v w) :
    Hidden (Across δ η) (Opposite δ η) p q r s x y z u v w :=
  ⟨h.three,h.swapPQ.three,h.swapQR.swapPQ.three,h.swapRS.swapQR.swapPQ.three,
    h.opposite,h.swapQR.opposite,h.swapRS.swapQR.opposite⟩

theorem Local.exact (h : Local 0 0 p q r s x y z u v w) :
    Reconstructed (centroid p q r s) p q r s x y z u v w ∧
    TwoStep (fun i j => ‖i-j‖^2 = 8/3) p q r s x y z u v w ∧
    Hidden (fun i j => ‖i-j‖^2 = 11/3) (fun i j => ‖i-j‖^2 = 16/3) p q r s x y z u v w := by
  have a : @Across V _ 0 0 = (fun i j => ‖i-j‖^2 = 11/3) := by
    funext i j
    apply propext
    unfold Across
    constructor
    · rintro ⟨l,r⟩; linarith
    intro he
    constructor <;> linarith
  have b : @Opposite V _ 0 0 = (fun i j => ‖i-j‖^2 = 16/3) := by
    funext i j
    apply propext
    unfold Opposite
    constructor
    · rintro ⟨l,r⟩; linarith
    intro he
    constructor <;> linarith
  exact ⟨h.reconstruct,by simpa [sub_eq_zero] using h.twoStep,
    by rw [← a,← b]; exact h.hidden⟩

assert_kernel_only bond_exact
assert_kernel_only angle_exact
assert_kernel_only Local.twoStep
assert_kernel_only Local.hidden
assert_kernel_only Local.exact

end TetraStereo.Combinatorics.Universal.Choice.Adam
