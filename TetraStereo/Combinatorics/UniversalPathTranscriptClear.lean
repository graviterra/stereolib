import TetraStereo.Combinatorics.UniversalPathTranscriptRing

/-!
# Each table in the cycle family admits a noncrossing realization

The supporting line through two consecutive parabola points strictly
separates the entire edge from every disjoint chord in projection.
The proof is independent of height, including along the closing edge.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Path.Transcript.Ring
open HexagonStrip Atlas.Height
noncomputable section

variable {n r k : ℕ} {a b : Fin n}

def edge (a b : Fin n) := a.val + 1 = b.val ∨ (a.val + 1 = n ∧ b.val = 0)

def support (a b : Fin n) (p : V) : ℝ :=
  (if a.val + 1 = b.val then (1 : ℝ) else -1) *
    (p 1 - (coord a + coord b)*p 0 + coord a * coord b)

private theorem eval (a b : Fin n) (z : Fin n → ℝ) (i : Fin n) :
    support a b (point coord z i) =
      (if a.val + 1 = b.val then (1 : ℝ) else -1) *
        ((coord i-coord a)*(coord i-coord b)) := by
  simp [support,point]
  split <;> ring

theorem positive (z : Fin n → ℝ) (e : edge a b) {i : Fin n} (ia : i ≠ a) (ib : i ≠ b) :
    0 < support a b (point coord z i) := by
  rw [eval]
  unfold coord
  rcases e with h|⟨h,g⟩
  · rw [if_pos h,one_mul]
    rcases show i.val < a.val ∧ i.val < b.val ∨ a.val < i.val ∧ b.val < i.val by omega with
      ⟨l,r⟩|⟨l,r⟩
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (by exact_mod_cast l))
        (sub_neg.mpr (by exact_mod_cast r))
    exact mul_pos (sub_pos.mpr (by exact_mod_cast l)) (sub_pos.mpr (by exact_mod_cast r))
  rw [if_neg (show ¬ a.val+1 = b.val by omega),neg_one_mul,neg_pos]
  have l : i.val < a.val := by omega
  have r : b.val < i.val := by omega
  exact mul_neg_of_neg_of_pos (sub_neg.mpr (by exact_mod_cast l)) (sub_pos.mpr (by exact_mod_cast r))

private theorem affine (a b : Fin n) (p q : V) (t : ℝ) :
    support a b (p + t • (q-p)) = (1-t)*support a b p + t*support a b q := by
  simp [support]
  split <;> ring

theorem disjoint (z : Fin n → ℝ) (e : edge a b) {c d : Fin n}
    (ca : c ≠ a) (cb : c ≠ b) (da : d ≠ a) (db : d ≠ b) :
    Separated (point coord z a) (point coord z b) (point coord z c) (point coord z d) := by
  intro s t _ ht same
  have h := congrArg (support a b) same
  rw [affine,affine,eval a b z a,eval a b z b] at h
  simp only [sub_self,mul_zero,zero_mul,add_zero] at h
  have hc := positive z e ca cb
  have hd := positive z e da db
  rcases ht.1.eq_or_lt with eq|lt
  · rw [← eq] at h
    linarith
  exact (ne_of_lt (add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr ht.2) hc.le) (mul_pos lt hd))) h

theorem clean (hr : 4 ≤ r) (hk : 0 < k) (T) (hT : T ∈ tables r k) :
    ∃ p : Fin ((r+1)*k) → V, table p = T ∧ Function.Injective p ∧
      ∀ a b c d, edge a b → c ≠ a → c ≠ b → d ≠ a → d ≠ b →
        Separated (p a) (p b) (p c) (p d) := by
  have inj : Function.Injective (coord (n := (r+1)*k)) := by
    intro i j h
    unfold coord at h
    exact Fin.ext (by exact_mod_cast h)
  unfold tables at hT
  rw [representation inj (plan hr hk) (independent r k)] at hT
  obtain ⟨b,rfl⟩ := hT
  exact ⟨_,rfl,simple coord inj _,fun _ _ _ _ e => disjoint _ e⟩

assert_kernel_only positive
assert_kernel_only disjoint
assert_kernel_only clean
end
end TetraStereo.Combinatorics.UniversalStereo.Path.Transcript.Ring
