import TetraStereo.Combinatorics.UniversalContactEncoding

/-!
# Unbounded minimal obstructions among contacts of a single fan

On an odd cycle of tips, every listed contact requires the same
squared-distance band [1,4]. The full cycle is impossible. Omitting
any one edge permits an injective realization at every parameter
in [1,2]. The underlying fan and its tip labels never change.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan.Encoding.Odd

open Set

abbrev Vertex (n : ℕ) := Fin (2*n+3)

variable {n : ℕ}

def k (n : ℕ) : Vertex n → ℚ := label Fin.val

theorem codes (n : ℕ) : Labels (k n) := labels_of_index Fin.val_injective

noncomputable def ring (es : List (Vertex n)) :=
  system (k n) es id (· + 1) (fun _ => false)

private theorem two_steps {x y z : Bool} (xy : x ≠ y) (yz : y ≠ z) : z = x := by
  decide +revert

private theorem no_coloring (b : Vertex n → Bool) (opp : ∀ i, b i ≠ b (i+1)) : False := by
  have next (m : ℕ) (hm : m+1 < 2*n+3) :
      b ⟨m,by omega⟩ ≠ b ⟨m+1,hm⟩ := by
    have step : (⟨m,by omega⟩ : Vertex n) + 1 = ⟨m+1,hm⟩ := by
      apply Fin.ext
      rw [Fin.val_add_eq_ite,Fin.val_one]
      simp only
      split <;> omega
    rw [← step]
    exact opp _
  have even (m : ℕ) (hm : m ≤ n+1) : b ⟨2*m,by omega⟩ = b 0 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      have same := two_steps (next (2*m) (by omega)) (next (2*m+1) (by omega))
      exact same.trans (ih (by omega))
  have last : (⟨2*(n+1),by omega⟩ : Vertex n) + 1 = 0 := by
    apply Fin.ext
    rw [Fin.val_add_eq_ite,Fin.val_one]
    simp only [Fin.val_zero]
    split <;> omega
  have neq := opp ⟨2*(n+1),by omega⟩
  rw [last] at neq
  exact neq (even (n+1) le_rfl)

/-- Alternate around the path left after the cut, changing the
reference parity at the cut to handle the wraparound edge. -/
def color (cut x : Vertex n) : Bool := decide ((x.val % 2 = 0) ↔ x.val ≤ cut.val)

theorem color_step {cut x : Vertex n} (ne : x ≠ cut) :
    color cut x ≠ color cut (x+1) := by
  have diff : x.val ≠ cut.val := fun h => ne (Fin.ext h)
  simp only [color,ne_eq,decide_eq_decide,Fin.val_add_eq_ite,Fin.val_one]
  split <;> omega

theorem missing_at {es : List (Vertex n)} {cut : Vertex n} (missing : cut ∉ es)
    {s : ℝ} (hs : s ∈ Icc (1:ℝ) 2) :
    ∃ p ∈ ring es, Function.Injective p ∧ AtBase (fun x => (k n x : ℝ)) s p ∧
      Marks (color cut) p := by
  have sat : Satisfies es id (· + 1) (fun _ => false) (color cut) := by
    intro x hx
    have ne : x ≠ cut := fun e => missing (e ▸ hx)
    simpa using color_step ne
  obtain ⟨p,hp,base,mark⟩ := ((codes n).at_iff hs).mpr sat
  exact ⟨p,hp,(codes n).injective hp,base,mark⟩

theorem feasible_iff (es : List (Vertex n)) :
    (ring es).Nonempty ↔ ∃ i, i ∉ es := by
  constructor
  · intro ok
    obtain ⟨b,hb⟩ := (codes n).nonempty_iff.mp ok
    by_contra! full
    exact no_coloring b (fun i => by simpa using hb i (full i))
  rintro ⟨cut,missing⟩
  obtain ⟨p,hp,_⟩ := missing_at missing (show (1:ℝ) ∈ Icc (1:ℝ) 2 by norm_num)
  exact ⟨p,hp⟩

theorem full_impossible (n : ℕ) : ¬ (ring (n := n) (List.finRange (2*n+3))).Nonempty := by
  rw [feasible_iff]
  simp

theorem proper_at {es : List (Vertex n)} (small : es.length < 2*n+3)
    {s : ℝ} (hs : s ∈ Icc (1:ℝ) 2) :
    ∃ p ∈ ring es, Function.Injective p ∧ AtBase (fun x => (k n x : ℝ)) s p := by
  have hole : ∃ i, i ∉ es := by
    by_contra! full
    have eq : es.toFinset = Finset.univ := by ext i; simp [full]
    have bound := List.toFinset_card_le (l := es)
    rw [eq,Finset.card_univ,Fintype.card_fin] at bound
    exact small.not_ge bound
  obtain ⟨cut,missing⟩ := hole
  obtain ⟨p,hp,inj,base,_⟩ := missing_at missing hs
  exact ⟨p,hp,inj,base⟩

/-- No fixed upper bound on the number of contacts to inspect can
guarantee a common realization from all smaller sublists. -/
theorem unbounded (m : ℕ) :
    ∃ n : ℕ, m < 2*n+3 ∧ ¬ (ring (n := n) (List.finRange (2*n+3))).Nonempty ∧
      ∀ es : List (Vertex n), es.length ≤ m → ∀ s ∈ Icc (1:ℝ) 2,
        ∃ p ∈ ring es, Function.Injective p ∧ AtBase (fun x => (k n x : ℝ)) s p := by
  exact ⟨m,by omega,full_impossible m,fun _ small _ hs => proper_at (by omega) hs⟩

assert_kernel_only color_step
assert_kernel_only missing_at
assert_kernel_only feasible_iff
assert_kernel_only full_impossible
assert_kernel_only proper_at
assert_kernel_only unbounded

end TetraStereo.Combinatorics.Universal.Flip.Fan.Encoding.Odd
