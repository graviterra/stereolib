import TetraStereo.Combinatorics.UniversalBinaryTable

/-!
# Five rational input positions per measurement

The two endpoints are raw cutoffs, not precomputed squares. The compiled
formula handles sign changes and strictness. All topology choices, even
requests for opposite hands, enter as data on a fixed set of sites.
-/
namespace TetraStereo.Combinatorics.Universal.Binary
open UniversalStereo UniversalCarbon HexagonStrip

inductive Port
  | active
  | mode (upper : Bool)
  | value (upper : Bool)
  deriving DecidableEq, Repr

def mode (p : Option ℚ) (s : Bool) : ℚ :=
  if p.isSome then (if s then -1 else 1) else 0

def entry (bs : List Band) : Port → ℚ
  | .active => if bs.isEmpty then 0 else 1
  | .mode false => mode (tight bs).lower (tight bs).openLeft
  | .mode true => mode (tight bs).upper (tight bs).openRight
  | .value false => (tight bs).lower.getD 0
  | .value true => (tight bs).upper.getD 0

variable {α : Type}

def comparePort (m a b : Expr α) : Formula α :=
  .or (.eq m 0) (.or (.and (.lt 0 m) (.le a b)) (.and (.lt m 0) (.lt a b)))

def testValue (sq : Bool) (v : Expr α) (f : Expr α → Formula α) : Formula α :=
  if sq then
    .or (.and (.le 0 v) (f (v*v))) (.and (.lt v 0) (f (-(v*v))))
  else f v

private theorem value_iff (ρ : α → ℝ) (sq : Bool) (v : Expr α)
    (q : ℚ) (hv : v.eval ρ = q) (f : Expr α → Formula α)
    (extn : ∀ x y, x.eval ρ = y.eval ρ → ((f x).Holds ρ ↔ (f y).Holds ρ)) :
    (testValue sq v f).Holds ρ ↔ (f (.rat (if sq then q*|q| else q))).Holds ρ := by
  cases sq
  · exact extn _ _ hv
  rcases le_or_gt 0 q with h|h
  · have h' : 0 ≤ (q:ℝ) := by exact_mod_cast h
    simp only [testValue,if_true,Formula.Holds,Expr.eval_ofNat,Nat.cast_zero,
      hv,h',not_lt.mpr h',true_and,false_and,or_false,abs_of_nonneg h]
    exact extn _ _ (by simp [hv])
  have h' : (q:ℝ) < 0 := by exact_mod_cast h
  simp only [testValue,if_true,Formula.Holds,Expr.eval_ofNat,Nat.cast_zero,
    hv,h',not_le.mpr h',true_and,false_and,false_or,abs_of_neg h]
  exact extn _ _ (by simp [hv])

def half (upper sq : Bool) (m v n d : Expr α) : Formula α :=
  testValue sq v (fun t =>
    if upper then comparePort m n (t*d) else comparePort m (t*d) n)

private theorem half_iff (ρ : α → ℝ) (upper sq : Bool) (m v n d : Expr α)
    (p : Option ℚ) (s : Bool) (hm : m.eval ρ = mode p s)
    (hv : v.eval ρ = (p.getD 0 : ℚ)) :
    (half upper sq m v n d).Holds ρ ↔
      match (if sq then p.map fun x => x*|x| else p) with
      | none => True
      | some q =>
        if upper then (if s then n.eval ρ < q*d.eval ρ else n.eval ρ ≤ q*d.eval ρ)
        else (if s then q*d.eval ρ < n.eval ρ else q*d.eval ρ ≤ n.eval ρ) := by
  unfold half
  rw [value_iff ρ sq v _ hv]
  · cases p <;> cases s <;> cases upper <;> cases sq <;>
      simp [comparePort,hm,mode]
  intro x y h
  cases upper <;> simp [comparePort,h]

def interval (r : Port → Expr α) (sq : Bool) (n d : Expr α) : Formula α :=
  .and (half false sq (r (.mode false)) (r (.value false)) n d)
    (half true sq (r (.mode true)) (r (.value true)) n d)

def Wired (ρ : α → ℝ) (r : Port → Expr α) (bs : List Band) :=
  ∀ i, (r i).eval ρ = (entry bs i : ℝ)

theorem interval_iff (ρ : α → ℝ) (r : Port → Expr α) (bs : List Band)
    (h : Wired ρ r bs) (sq : Bool) (n d : Expr α) :
    (interval r sq n d).Holds ρ ↔
      ((if sq then (tight bs).signed else tight bs).test n d).Holds ρ := by
  rw [interval,Formula.Holds,
    half_iff _ _ _ _ _ _ _ _ _ (h (.mode false)) (h (.value false)),
    half_iff _ _ _ _ _ _ _ _ _ (h (.mode true)) (h (.value true))]
  generalize tight bs = b
  obtain ⟨lo,hi,s,t⟩ := b
  cases sq <;> cases lo <;> cases hi <;> cases s <;> cases t <;> simp [Band.test,Band.signed]

assert_kernel_only interval_iff
end TetraStereo.Combinatorics.Universal.Binary
