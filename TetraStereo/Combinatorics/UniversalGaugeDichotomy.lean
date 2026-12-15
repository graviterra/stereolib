import TetraStereo.Combinatorics.UniversalGaugeThreshold

/-! # The exact optimum of either metric decides three-colorability

Soft edges always charge one of two costs. The other edges charge zero
or strictly more. A graph-independent assignment avoids all the latter
charges even on noncolorable inputs.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Gauge.Tripod
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

variable {n : ℕ} {ρ ε : ℝ} {x y : Site n} {E : Fin n → Fin n → Prop}

def Hard (x y : Site n) := (x.2 = 1 ∧ y.2 = 2) ∨ (x.2 = 0 ∧ y.2 = 3)

theorem split_wire (e : wire E x y) : Soft x y ∨ Hard x y := by
  rcases e with ⟨p,q⟩|⟨_,q⟩|⟨p,q⟩|⟨_,q⟩
  · exact .inl ⟨p,.inl q⟩
  · exact .inr (.inl q)
  · exact .inl ⟨p,.inr q⟩
  exact .inr (.inr q)

theorem soft_copy (e : Soft x y) (c d : Color) : Correct x.2 y.2 c d ↔ c = d := by
  rcases e.2 with ⟨p,q⟩|⟨p,q⟩ <;> rw [p,q] <;> norm_num [Correct,Fin.ext_iff]

theorem hard_options (sq : Bool) (h : ρ ∈ Set.Ioc (0:ℝ) 1) (e : Hard x y) (c d : Color) :
    (Correct x.2 y.2 c d ∧ gap sq ρ x y c d = 0) ∨
    (¬ Correct x.2 y.2 c d ∧ copyCost sq n ρ 8 < gap sq ρ x y c d) := by
  have link : Allowed x.2 y.2 := .inr (e.imp_right Or.inr)
  rw [gap_eq sq ρ link]
  have miss : ∀ a b : ℝ, a ∈ Set.Icc (0:ℝ) 8 → b ∈ Set.Icc (0:ℝ) 8 → |a-b| = 8 →
      copyCost sq n ρ 8 < residual sq ρ (place x) (place y) a b :=
    fun _ _ ha hb eq => expensive sq h link ha hb eq
  rcases e with ⟨p,q⟩|⟨p,q⟩ <;> rw [p,q] <;> by_cases k : c = d <;>
    norm_num [weight,Correct,delta,k,zero_residual] <;> apply miss <;> norm_num

theorem copies_low (sq : Bool) (h : ρ ∈ Set.Ioc (0:ℝ) 1) {c : Site n → Color}
    (ok : Copies E c) : Compare E sq ρ (copyCost sq n ρ 0) c := by
  intro x y edge
  have good := ok _ _ edge
  rcases split_wire edge with soft | hard
  · rw [copy_value _ _ soft,delta,if_pos ((soft_copy soft _ _).mp good)]
  rw [((hard_options sq h hard (c x) (c y)).resolve_right (fun k => k.1 good)).2]
  exact nonneg_cost _ _ _ _

theorem below_high (sq : Bool) (h : ρ ∈ Set.Ioc (0:ℝ) 1) {c : Site n → Color}
    (ok : Compare E sq ρ ε c) (small : ε < copyCost sq n ρ 8) : Copies E c := by
  intro x y edge
  have cheap := (ok x y edge).trans_lt small
  rcases split_wire edge with soft | hard
  · rw [copy_value _ _ soft,delta] at cheap
    exact (soft_copy soft _ _).mpr (by split at cheap <;> first | assumption | exact (lt_irrefl _ cheap).elim)
  exact ((hard_options sq h hard _ _).resolve_right (fun k => cheap.asymm k.2)).1

def fallback (x : Site n) : Color := if x.2 = 3 then 1 else 0

theorem high_attained (sq : Bool) (h : ρ ∈ Set.Ioc (0:ℝ) 1) :
    Compare E sq ρ (copyCost sq n ρ 8) fallback := by
  intro x y edge
  rcases split_wire edge with soft | hard
  · rw [copy_value _ _ soft,delta]
    split
    · exact (cost_order sq (by have := x.1.isLt; omega) h).le
    exact le_rfl
  have good : Correct x.2 y.2 (fallback x) (fallback y) := by
    rcases hard with ⟨p,q⟩|⟨p,q⟩ <;> norm_num [Correct,fallback,p,q,Fin.ext_iff]
  rw [((hard_options sq h hard _ _).resolve_right (fun k => k.1 good)).2]
  exact nonneg_cost _ _ _ _

theorem exact_threshold (hn : 0 < n) (h : ρ ∈ Set.Ioc (0:ℝ) 1) (sq : Bool)
    (E : Fin n → Fin n → Prop) (ε : ℝ) :
    (∃ c, Compare E sq ρ ε c) ↔ copyCost sq n ρ 8 ≤ ε ∨
      (copyCost sq n ρ 0 ≤ ε ∧ Colorable E) := by
  constructor
  · rintro ⟨c,ok⟩
    by_cases high : copyCost sq n ρ 8 ≤ ε
    · exact .inl high
    have good := below_high sq h ok (lt_of_not_ge high)
    let i : Fin n := ⟨0,hn⟩
    have edge : wire E (i,0) (i,1) := .inl ⟨rfl,rfl,rfl⟩
    have soft : Soft (i,0) (i,1) := ⟨rfl,.inl ⟨rfl,rfl⟩⟩
    have bound := ok _ _ edge
    rw [copy_value _ _ soft,delta,if_pos ((soft_copy soft _ _).mp (good _ _ edge))] at bound
    exact .inr ⟨bound,(copies_exists E).mp ⟨c,good⟩⟩
  rintro (high | ⟨low,color⟩)
  · exact ⟨fallback,fun x y e => (high_attained sq h x y e).trans high⟩
  obtain ⟨c,good⟩ := (copies_exists E).mpr color
  exact ⟨c,fun x y e => (copies_low sq h good x y e).trans low⟩

theorem ring_exact (hn : 0 < n) (hr : ρ ∈ Set.Ioo (0:ℝ) 1) (sq : Bool)
    (es : List (Fin n × Fin n)) (ε : ℝ) :
    (∃ σ, passes sq ρ ε es σ) ↔ copyCost sq n ρ 8 ≤ ε ∨
      (copyCost sq n ρ 0 ≤ ε ∧ Colorable (relation es)) := by
  rw [← exact_threshold hn ⟨hr.1,hr.2.le⟩]
  have link (σ : Assignment (Site n)) :
      passes sq ρ ε es σ ↔ Compare (relation es) sq ρ ε (chosen σ) := by
    unfold Compare
    rw [← wires_relation]
    cases sq <;> exact ⟨fun h x y e => h (x,y) e,fun h z e => h z.1 z.2 e⟩
  simp only [link]
  exact ⟨fun ⟨σ,t⟩ => ⟨_,t⟩,fun ⟨c,t⟩ => ⟨cyclic ∘ c,by rwa [chosen_cyclic]⟩⟩

assert_kernel_only hard_options
assert_kernel_only copies_low
assert_kernel_only below_high
assert_kernel_only high_attained
assert_kernel_only exact_threshold
assert_kernel_only ring_exact
end
end TetraStereo.Combinatorics.UniversalStereo.Gauge.Tripod
