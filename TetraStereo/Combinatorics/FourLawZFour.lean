import TetraStereo.Combinatorics.FourLawZMaximal

namespace TetraStereo.Four.Law.Spectral.Binary
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

open Select Closing Multiplier
variable {p : ℕ} [Fact p.Prime] {x y : ZMod p → Bool} {g : Steps p}

theorem dyadic_tie (hp : Odd p) (h : Fixed x (-1)) (hg : Generated g)
    (nontriv : ∃ i, x (i*4) ≠ x i) {m : ℕ}
    (bound : ∀ n, Orders (profile x) g n → n ∣ 2^m) (tie : Tie6 x y) :
    x ∈ views y := by
  let u := Units.mk0 (2 : ZMod p) (MirrorBits.nonzero_two hp)
  have no : ¬Fixed x (u^2) := by
    obtain ⟨i,hi⟩ := nontriv
    intro f
    apply hi
    have e : (u^2).val = (4 : ZMod p) := by simp [u];ring
    simpa only [e] using f i
  obtain ⟨s,i,ns,cover⟩ := top_mode hp h g no bound
  obtain ⟨a,_,dy⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (bound _ ⟨s,i,ns,rfl⟩)
  let d := Additive.ofMul u
  have kill : s d ^ (2^a : ℕ) = 1 := by
    rw [← dy,← AddChar.nsmul_apply,period hg s,AddChar.zero_apply]
  have ne : s d ^ 2 ≠ 1 := by
    intro e
    apply no
    apply from_fixed_modes hp h
    intro t j nz
    obtain ⟨b,rfl⟩ := multiple hg (cover _ ⟨t,j,nz,rfl⟩)
    change (b • s) (2 • d) = 1
    rw [AddChar.nsmul_apply,s.map_nsmul_eq_pow,e,one_pow]
  obtain ⟨k,hk⟩ := quarter kill ne
  have hd : s (Additive.ofMul (u^(2^k : ℕ))) ^ 2 = -1 := by
    change s ((2^k : ℕ) • d) ^ 2 = -1
    rw [s.map_nsmul_eq_pow,hk]
  obtain ⟨l,nl⟩ := forced hp h hg ns dy cover (2^k) (by simp [u]) hd
  have around : Around x (-1) := ⟨0,by rwa [show step 0 1 x = x by funext i;simp [step]]⟩
  exact aligned hp tie around (dyadic_align hg (profile_rat x) (profile_rat y)
    (profile_deck tie) ns nl dy cover)

/-- On a prime with a power of two directions modulo sign, a single
failure of invariance under multiplication by four about a reflection
center suffices. The center need not be known to the scanner. -/
theorem four_six (hp : Odd p) {m : ℕ} (size : (p-1)/2 = 2^m)
    (c : ZMod p) (h : Fixed (step c 1 x) (-1)) (nontriv : ∃ i, x (c+i*4) ≠ x (c+i))
    (y : ZMod p → Bool) : parityCounts 6 x = parityCounts 6 y ↔ x ∈ views y := by
  obtain ⟨g,hg⟩ := generator (G := Steps p)
  have nz : ∃ i, step c 1 x (i*4) ≠ step c 1 x i := by simpa [step]
  have bound (n) (hn : Orders (profile (step c 1 x)) g n) : n ∣ 2^m := by
    rw [← size];exact pair_period hp n hn
  rw [one_arity (by decide) (by decide)]
  refine ⟨fun eq => ?_,fun u => view_eq u 6⟩
  have pick (v : ZMod p → Bool) (e : wt x = wt v) (f : scans 6 x = scans 6 v) :
      scans (orderAt p) x = scans (orderAt p) v :=
    (Closing.shift x c _).symm.trans (view_eq (dyadic_tie hp h hg nz bound (y := v)
      ⟨(wt_step x c 1).trans e,no_tie hp _,(Closing.shift x c _).trans f⟩) _)
  apply (cutoff (n := p) (k := orderAt p)).mp le_rfl
  rcases wt_layer (project_scans (by decide : 2 ≤ 6) eq.symm) with e|e
  · exact pick y e eq
  have fy : flip y ∈ views y := by
    apply has_view.mpr
    refine ⟨0,1,Or.inr ?_⟩
    funext i;simp [flip,step]
  exact (pick (flip y) e (eq.trans (view_eq fy 6).symm)).trans (view_eq fy _)

assert_kernel_only dyadic_tie
assert_kernel_only four_six
#print axioms four_six

end
end TetraStereo.Four.Law.Spectral.Binary
