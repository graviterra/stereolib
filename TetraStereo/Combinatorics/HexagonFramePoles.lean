import TetraStereo.Combinatorics.HexagonFramePin

/-!
# Chair or boat is independent of the ordering of a six-ring

In a realized local form there is at most one unordered pair with squared
distance 25/9. It exists precisely for the boat. Thus a second overlap
on the same labels reads the same bit and, if it reads a boat, gives
exactly the same pair of poles.
-/

namespace TetraStereo.Combinatorics.HexagonFrame
open HexagonStrip
open scoped InnerProductSpace

theorem Tetra.distal_spans {a b c : V} (h : Tetra a b c) (i : Bool) :
    ‖distal a b c i - a‖^2 = 8/3 ∧ ‖distal a b c i - (a-c)‖^2 = 1 ∧
    ‖distal a b c i - b‖^2 = 8/3 ∧ ‖distal a b c i - (b-c)‖^2 = 1 := by
  cases i <;> simp only [distal, Bool.false_eq_true, if_false, if_true,
    norm_sub_sq_real, norm_add_sq_real, real_inner_smul_left, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, inner_sub_left, inner_sub_right, inner_add_left,
    real_inner_self_eq_norm_sq, h.aa,h.bb,h.cc,h.ab,h.ac,h.bc,h.ba,h.ca,h.cb] <;> norm_num

end TetraStereo.Combinatorics.HexagonFrame

namespace TetraStereo.Combinatorics.HexagonCage
open HexagonStrip HexagonFrame

variable {I : Type} {p : I → V} {r s : Ring I} {a b c a' b' c' : V} {i j : Bool}

private def poleGap (p : I → V) (x y : I) := ‖p x - p y‖^2 = 25/9

private theorem other_gap {x y : I} {v : ℝ} (h : ‖p x - p y‖^2 = v) (hv : v ≠ 25/9) :
    ¬ poleGap p x y ∧ ¬ poleGap p y x := by
  unfold poleGap
  rw [norm_sub_rev (p y), h]
  exact ⟨hv,hv⟩

private theorem scale_ne (v : ℝ) (h : v = 1 ∨ v = 8/3 ∨ v = 11/3) :
    v ≠ 25/9 := by rcases h with rfl|rfl|rfl <;> norm_num

set_option maxHeartbeats 900000 in
theorem Form.poles (t : Form p r a b c i)
    {x y : I} (hx : x ∈ r.sites) (hy : y ∈ r.sites) (he : ‖p x - p y‖^2 = 25/9) :
    i = true ∧ ((x = r.x ∧ y = r.c) ∨ (x = r.c ∧ y = r.x)) := by
  have g : poleGap p x y := he
  have self (j : I) : ¬ poleGap p j j := by norm_num [poleGap]
  have d₁ := scale_ne 1 (Or.inl rfl)
  have d₂ := scale_ne (8/3) (Or.inr (.inl rfl))
  have d₃ := scale_ne (11/3) (Or.inr (.inr rfl))
  have hax := other_gap (p := p) (x := r.a) (y := r.x)
    (by rw [t.A,add_sub_cancel_left,t.tetra.aa]) d₁
  have hbx := other_gap (p := p) (x := r.b) (y := r.x)
    (by rw [t.B,add_sub_cancel_left,t.tetra.bb]) d₁
  have hau := other_gap (p := p) (x := r.a) (y := r.u)
    (by rw [t.A,t.U,add_sub_add_left_eq_sub,sub_sub_cancel,t.tetra.cc]) d₁
  have hbz := other_gap (p := p) (x := r.b) (y := r.z)
    (by rw [t.B,t.Z,add_sub_add_left_eq_sub,sub_sub_cancel,t.tetra.cc]) d₁
  obtain ⟨ha,hu,hb,hz⟩ := t.tetra.distal_spans i
  have hcu := other_gap (p := p) (x := r.c) (y := r.u)
    (by rw [t.C,t.U,add_sub_add_left_eq_sub,hu]) d₁
  have hcz := other_gap (p := p) (x := r.c) (y := r.z)
    (by rw [t.C,t.Z,add_sub_add_left_eq_sub,hz]) d₁
  have hca := other_gap (p := p) (x := r.c) (y := r.a)
    (by rw [t.C,t.A,add_sub_add_left_eq_sub,ha]) d₂
  have hcb := other_gap (p := p) (x := r.c) (y := r.b)
    (by rw [t.C,t.B,add_sub_add_left_eq_sub,hb]) d₂
  have hux := other_gap (p := p) (x := r.u) (y := r.x)
    (by rw [t.U,add_sub_cancel_left,norm_sub_sq_real,t.tetra.aa,t.tetra.cc,t.tetra.ac]; norm_num) d₂
  have hzx := other_gap (p := p) (x := r.z) (y := r.x)
    (by rw [t.Z,add_sub_cancel_left,norm_sub_sq_real,t.tetra.bb,t.tetra.cc,t.tetra.bc]; norm_num) d₂
  have hab : ‖p r.a - p r.b‖^2 = 8/3 := by
    rw [t.A,t.B,add_sub_add_left_eq_sub,norm_sub_sq_real,t.tetra.aa,t.tetra.bb,t.tetra.ab]
    norm_num
  have hab' := other_gap hab d₂
  have huz := other_gap (p := p) (x := r.u) (y := r.z)
    (by rw [t.U,t.Z,add_sub_add_left_eq_sub,sub_sub_sub_cancel_right]
        rwa [t.A,t.B,add_sub_add_left_eq_sub] at hab) d₂
  have haz := other_gap t.other_pairs.1 d₃
  have hbu := other_gap t.other_pairs.2 d₃
  have heq : (x = r.x ∧ y = r.c) ∨ (x = r.c ∧ y = r.x) := by
    simp only [Ring.sites,List.mem_cons,List.not_mem_nil,or_false] at hx hy
    have hself := self y
    grind (splits := 16)
  refine ⟨?_,heq⟩
  rw [← t.read, boat,decide_eq_true_eq]
  rcases heq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rwa [norm_sub_rev]
  · exact he

theorem Form.pair_agree (t : Form p r a b c i) (u : Form p s a' b' c' j)
    (e : r.sites.Perm s.sites) (hi : i = true) :
    j = true ∧ ((r.x = s.x ∧ r.c = s.c) ∨ (r.x = s.c ∧ r.c = s.x)) := by
  have h : ‖p r.x - p r.c‖^2 = 25/9 := by
    rw [norm_sub_rev]
    exact of_decide_eq_true (t.read.trans hi)
  exact u.poles (e.subset (by simp [Ring.sites])) (e.subset (by simp [Ring.sites])) h

theorem Form.agree (t : Form p r a b c i) (u : Form p s a' b' c' j)
    (e : r.sites.Perm s.sites) : i = j := by
  cases i <;> cases j
  · rfl
  · exact (u.pair_agree t e.symm rfl).1
  · exact (t.pair_agree u e rfl).1.symm
  · rfl

assert_kernel_only Form.poles
assert_kernel_only Form.pair_agree
assert_kernel_only Form.agree

end TetraStereo.Combinatorics.HexagonCage
