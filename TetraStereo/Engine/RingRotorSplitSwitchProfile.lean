import TetraStereo.Engine.RingRotorSplitSwitchAsymptotic

/-!
# Two local shapes from the order of the dominant contributions

Suppose the initial block contributes a nonvanishing direct sum but
negligible reciprocal sum, or vice versa. The two prefix bounds then
have the same limit for *any* finite normalized limit of the continuation.
At a balanced switch the two possible compositions become 1+t and t/(1+t).
-/
set_option autoImplicit false
noncomputable section
open Filter Topology
namespace TetraStereo.Engine.RingSaddle.Response

variable {a t : ℝ}
section
variable {b : ℝ} {u v : Word}

theorem normalized (ha : 0 ≤ a) (ht : 0 < t) (hu : Good u) (hv : Good v)
    (hb : 0 < b) :
    shunt (Q u * b / t) (W a u / b + P u * reading a v t / b) ≤
      reading a (u++v) t / b ∧
    reading a (u++v) t / b ≤ W a u / b + shunt (Q u * b / t) (P u * reading a v t / b) := by
  obtain ⟨hl,hh⟩ := envelope ha (hu.scale_good ht) (hv.scale_good ht).valid
  have hp : P (scale t u) = P u := by simp [P,scale,List.map_map,Function.comp_def]
  have hs : scale t (u++v) = scale t u ++ scale t v := List.map_append
  have he (x : ℝ) : shunt (Q u / t) x / b = shunt (Q u * b / t) (x/b) := by
    rw [shunt,shunt,div_right_comm]
    have h : Q u * b / t * (x/b) = Q u / t * x := by field_simp
    rw [h]
  rw [(scale_sums a t u).1,(scale_sums a t u).2,hp] at hl hh
  unfold reading
  rw [hs]
  constructor
  · rw [← add_div,← he]
    exact div_le_div_of_nonneg_right hl hb.le
  · rw [← he,← add_div]
    exact div_le_div_of_nonneg_right hh hb.le

theorem shunt_lim {q x : ℕ → ℝ} {Q X : ℝ}
    (hq : Tendsto q atTop (𝓝 Q)) (hx : Tendsto x atTop (𝓝 X))
    (h : 0 ≤ Q) (g : 0 ≤ X) :
    Tendsto (fun n => shunt (q n) (x n)) atTop (𝓝 (shunt Q X)) :=
  hx.div ((hq.mul hx).const_add 1) (by positivity)

end
variable {u v : ℕ → Word} {b : ℕ → ℝ} {A R X : ℝ}

theorem profile (ha : 0 ≤ a) (ht : 0 < t)
    (hg : ∀ᶠ n in atTop, Good (u n) ∧ Good (v n) ∧ 0 < b n)
    (hw : Tendsto (fun n => W a (u n) / b n) atTop (𝓝 A))
    (hq : Tendsto (fun n => Q (u n) * b n) atTop (𝓝 R))
    (hx : Tendsto (fun n => P (u n) * reading a (v n) t / b n) atTop (𝓝 X))
    (hA : 0 ≤ A) (hR : 0 ≤ R) (hX : 0 ≤ X) (hz : A = 0 ∨ R = 0) :
    Tendsto (fun n => reading a (u n ++ v n) t / b n) atTop (𝓝 (A + shunt (R/t) X)) := by
  have hl := shunt_lim (hq.div_const t) (hw.add hx) (by positivity) (by positivity)
  have hh := hw.add (shunt_lim (hq.div_const t) hx (by positivity) hX)
  have he : shunt (R/t) (A+X) = A + shunt (R/t) X := by
    rcases hz with rfl|rfl <;> simp [shunt]
  rw [he] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hh
    (hg.mono fun _ h => (normalized ha ht h.1 h.2.1 h.2.2).1)
    (hg.mono fun _ h => (normalized ha ht h.1 h.2.1 h.2.2).2)

theorem rise (ha : 0 ≤ a) (ht : 0 < t)
    (hg : ∀ᶠ n in atTop, Good (u n) ∧ Good (v n) ∧ 0 < b n)
    (hw : Tendsto (fun n => W a (u n) / b n) atTop (𝓝 1))
    (hq : Tendsto (fun n => Q (u n) * b n) atTop (𝓝 0))
    (hx : Tendsto (fun n => P (u n) * reading a (v n) t / b n) atTop (𝓝 t)) :
    Tendsto (fun n => reading a (u n ++ v n) t / b n) atTop (𝓝 (1+t)) := by
  simpa [shunt] using profile ha ht hg hw hq hx zero_le_one le_rfl ht.le (Or.inr rfl)

theorem fall (ha : 0 ≤ a) (ht : 0 < t)
    (hg : ∀ᶠ n in atTop, Good (u n) ∧ Good (v n) ∧ 0 < b n)
    (hw : Tendsto (fun n => W a (u n) / b n) atTop (𝓝 0))
    (hq : Tendsto (fun n => Q (u n) * b n) atTop (𝓝 1))
    (hx : Tendsto (fun n => P (u n) * reading a (v n) t / b n) atTop (𝓝 1)) :
    Tendsto (fun n => reading a (u n ++ v n) t / b n) atTop (𝓝 (t/(1+t))) := by
  have he : 0 + shunt (1/t) 1 = t/(1+t) := by
    unfold shunt
    field_simp
    ring
  rw [← he]
  exact profile ha ht hg hw hq hx le_rfl zero_le_one zero_le_one (Or.inl rfl)

assert_kernel_only rise
assert_kernel_only fall
end TetraStereo.Engine.RingSaddle.Response
