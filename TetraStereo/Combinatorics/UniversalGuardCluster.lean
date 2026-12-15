import TetraStereo.Combinatorics.UniversalGuardBits
import TetraStereo.Combinatorics.UniversalGuardPanel

/-!
# Arbitrarily many mandatory irrational probes of one ordinary length

One labeled cube, one common length. The words change only the prescribed
UAV bend. All words pass at every rational length in a common interval.
Every complete universal test set must include every word's own failure.
-/
noncomputable section
namespace TetraStereo.Combinatorics.Universal.Guard.Bridge
open Filter Panel

def span (N : ℕ) := Set.Icc (1-tilt N) (1-4*tilt N/5)
def root (N : ℕ) {m : ℕ} (i : Fin m) := exception (N+i.val)

theorem nest {N n : ℕ} (lo : 20 ≤ N) (h : N ≤ n) (k : 10*n ≤ 11*N) :
    span N ⊆ interval n ∧ exception n ∈ span N := by
  have a : (20:ℝ) ≤ N := by exact_mod_cast lo
  have b : (N:ℝ) ≤ n := by exact_mod_cast h
  have c : 10*(n:ℝ) ≤ 11*N := by exact_mod_cast k
  have u : (0:ℝ) < N := by linarith
  have v : (0:ℝ) < n := by linarith
  have l : (n:ℝ) < Real.sqrt ((n:ℝ)^2+1) :=
    (Real.lt_sqrt v.le).mpr (by linarith)
  have r : Real.sqrt ((n:ℝ)^2+1) < n+1/10 :=
    (Real.sqrt_lt (by positivity) (by positivity)).mpr (by linarith)
  have E : 1 - tilt n < exception n ∧ exception n < 1-9*tilt n/10 := by
    unfold tilt exception
    constructor <;> field_simp <;> linarith
  have e := one_div_le_one_div_of_le u b
  have g : 10*tilt N ≤ 11*tilt n := by
    unfold tilt
    field_simp
    linarith
  change tilt n ≤ tilt N at e
  have p := (tilt_bounds (lo.trans h)).1
  constructor
  · rintro x ⟨hx,hy⟩
    constructor <;> linarith
  constructor <;> linarith [E.1,E.2]

theorem distinct {n k : ℕ} (hn : 20 ≤ n) (hk : 20 ≤ k)
    (e : exception n = exception k) : n = k := by
  have f (j : ℕ) (h : 20 ≤ j) :=
    (exception_iff h (show exception j ∈ interval j from
      ⟨(interior h).1.le,(interior h).2.le⟩)).mpr rfl
  have a := f n hn
  rw [e] at a
  have p := (interval_bounds hk (show exception k ∈ interval k from
    ⟨(interior hk).1.le,(interior hk).2.le⟩)).1
  have eq : tilt n = tilt k := by
    apply mul_right_cancel₀ p.ne'
    linarith only [a,f k hk]
  simpa [tilt,one_div] using eq

def response (N m : ℕ) (r : ℝ) (i : Fin m) : Bool := by
  classical exact decide (Design.possible (code (N+i.val)) (fun _ => r) ())

theorem response_true (N m : ℕ) (r : ℝ) (i : Fin m) :
    response N m r i = true ↔ Design.possible (code (N+i.val)) (fun _ => r) () := by
  simp [response]

structure Spread (N m : ℕ) : Prop where
  inside : ∀ i : Fin m, root N i ∈ span N
  irrat : ∀ i : Fin m, Irrational (root N i)
  injective : Function.Injective (root N (m:=m))
  table : ∀ r ∈ span N, ∀ i : Fin m, response N m r i = true ↔ r ≠ root N i

theorem spread (m : ℕ) : ∀ᶠ N in atTop, Spread N m := by
  obtain ⟨K,H⟩ := eventually_atTop.1 compiled
  filter_upwards [eventually_ge_atTop K,eventually_ge_atTop 20,
    eventually_ge_atTop (10*m)] with N hN lo hi
  have e (i : Fin m) := nest (n:=N+i.val) lo (by omega) (by omega)
  refine ⟨fun i => (e i).2,fun i => irrational (by omega),?_,?_⟩
  · intro i j h
    exact Fin.ext (Nat.add_left_cancel (distinct (n:=N+i.val) (k:=N+j.val)
      (by omega) (by omega) h))
  intro r hr i
  rw [response_true]
  exact H _ (by omega) _ ((e i).1 hr)

variable {N m : ℕ}

theorem Spread.rational (s : Spread N m) (q : ℚ) (hq : (q:ℝ) ∈ span N) (i : Fin m) :
    response N m q i = true := (s.table _ hq i).mpr ((s.irrat i).ne_rat q).symm

theorem Spread.mandatory (s : Spread N m) {t : Finset ℝ}
    (h : Captures (span N) (response N m) t) (i : Fin m) : root N i ∈ t := by
  obtain ⟨r,a,b⟩ := h.2 _ (s.inside i) i
  have e : r = root N i := by
    by_contra ne
    exact (s.table _ (s.inside i) i).mp (b ▸ (s.table _ (h.1 _ a) i).mpr ne) rfl
  exact e ▸ a

theorem Spread.minimum (s : Spread N m) (hm : 2 ≤ m) :
    ∃ t : Finset ℝ, Captures (span N) (response N m) t ∧ t.card = m ∧
      ∀ v, Captures (span N) (response N m) v → t ⊆ v := by
  classical
  let t := Finset.univ.image (root N (m:=m))
  have sub (v : Finset ℝ) (h : Captures (span N) (response N m) v) : t ⊆ v := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact s.mandatory h i
  have ct : t.card = m := by
    rw [Finset.card_image_of_injective _ s.injective,Finset.card_univ,Fintype.card_fin]
  obtain ⟨v,h,c⟩ := small (span N) (response N m)
  rw [Fintype.card_fin,max_eq_right hm,← ct] at c
  exact ⟨t,(Finset.eq_of_subset_of_card_le (sub v h) c).symm ▸ h,ct,sub⟩

assert_kernel_only nest
assert_kernel_only distinct
assert_kernel_only response_true
assert_kernel_only spread
assert_kernel_only Spread.rational
assert_kernel_only Spread.mandatory
assert_kernel_only Spread.minimum
end TetraStereo.Combinatorics.Universal.Guard.Bridge
