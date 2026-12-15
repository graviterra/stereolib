import TetraStereo.Combinatorics.HexagonRuntimeInventory

/-!
# Degree-sensitive bound with a duplicate-free list of atom labels

Scanning the adjacency table still costs a whole row per query, but
each extension now branches at most d ways. The link count is at most
n (d^8 + d^7). At degree four the root search has degree at most four
in n. The fallback girth check contributes the only fifth-degree term.
-/

namespace TetraStereo.Combinatorics.HexagonCage.Runtime

def degreeBudget (n d : ℕ) : Budget :=
  let a : Budget := ⟨d,(start n).scan.work⟩
  let roots := ((start n).branch (a.branch (a.branch (a.branch (a.branch a.scan))))).scan
  let leaves := (a.branch (a.branch a.scan)).plus (a.branch a.scan)
  (roots.branch leaves).scan

theorem degreeBudget_size (n d : ℕ) : (degreeBudget n d).size = n * (d^8 + d^7) := by
  simp only [degreeBudget,Budget.scan,Budget.branch,Budget.plus,start]
  ring

def degreeDiscovery (n d : ℕ) :=
  (degreeBudget n d).work + searchCost n (degreeBudget n d).size + 1

def degreeSetup (n d : ℕ) := degreeDiscovery n d + girthCost n + 2

theorem degree_four_discovery (n : ℕ) :
    degreeDiscovery n 4 =
      966367641600*n^4 + 2120641085440*n^3 + 2511530*n^2 + 1448958*n + 13 := by
  rw [degreeDiscovery,degreeBudget_size]
  simp only [degreeBudget,Budget.scan,Budget.branch,Budget.plus,start,searchCost,
    growthCost,queryCost,indexSize,spanCost,loop]
  ring

theorem degree_four_setup (n : ℕ) :
    degreeSetup n 4 =
      2*n^5 + 966367641606*n^4 + 2120641085442*n^3 + 2511532*n^2 + 1448962*n + 18 := by
  rw [degreeSetup,degree_four_discovery]
  unfold girthCost loop
  ring

variable {I : Type} [Fintype I] [DecidableEq I] (G : I → I → Prop) [DecidableRel G]
  {atoms : List I} {d : ℕ}

def MaxDegree (d : ℕ) : Prop :=
  ∀ x, (Finset.univ.filter (fun y => G x y)).card ≤ d

omit [DecidableEq I] in
private theorem row_limit (h : MaxDegree G d) (nd : atoms.Nodup) (x : I) :
    (adjM G atoms x).out.length ≤ d := by
  classical
  have hn : (neighbours G atoms x).Nodup := nd.filter _
  change (neighbours G atoms x).length ≤ d
  rw [← List.toFinset_card_of_nodup hn]
  apply le_trans _ (h x)
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hi)).2⟩

theorem poolM_degree (h : MaxDegree G d) (nd : atoms.Nodup) :
    Fits (poolM G atoms) (degreeBudget (Fintype.card I) d) := by
  let n := Fintype.card I
  have h₀ : Fits (unitOp atoms) (start n) := ⟨nd.length_le_card,le_rfl⟩
  have ha (i : I) : Fits (adjM G atoms i) ⟨d,(start n).scan.work⟩ :=
    ⟨row_limit G h nd i,(h₀.filter (fun j => decide (G i j))).work⟩
  unfold poolM degreeBudget sixM fromM
  apply Fits.filter
  apply Fits.flat
  · apply Fits.filter
    apply h₀.flat
    intro x
    apply (ha x).flat
    intro a
    apply (ha a).flat
    intro u
    apply (ha u).flat
    intro c
    apply (ha c).flat
    intro z
    exact (ha z).map _
  · intro r
    apply Fits.append
    · apply (ha _).flat
      intro w
      apply (ha _).flat
      intro k
      exact (ha k).map _
    · apply (ha _).flat
      intro y
      exact (ha y).map _

theorem findM_degree (h : MaxDegree G d) (nd : atoms.Nodup) :
    (findM G atoms).steps ≤ degreeDiscovery (Fintype.card I) d :=
  Nat.add_le_add_right (Nat.add_le_add (poolM_degree G h nd).work
    (searchM_bound (poolM_degree G h nd).size)) _

theorem runM_degree (h : MaxDegree G d) (nd : atoms.Nodup)
    (hands : List (Hand I)) (saturated : Bool) :
    let n := Fintype.card I
    let j := hands.length
    (runM G atoms hands saturated).steps ≤ degreeSetup n d +
      (if saturated then capCost n j else overhead n j + 2^(freeCount G atoms)*perWord n j) := by
  have hd := findM_degree G h nd
  simp only [runM,Meter.next,findM_out,degreeSetup,freeCount]
  cases e : findCover G atoms with
  | none =>
    simp only [Meter.localOp,girthM_steps]
    omega
  | some t =>
    have hl := rings_bound G atoms e
    cases saturated
    · have hc := (solveM_bound G t hands).trans (bareWork_mono hl)
      rw [bareWork_affine] at hc
      simp only [Meter.localOp,Bool.false_eq_true,if_false,overhead,perWord]
      omega
    · have hc := (solveCapM_steps G t hands).le.trans (capWork_mono hl)
      simp only [Meter.localOp,if_true,capCost]
      omega

/-- On a successful cover search the fallback girth check never runs. -/
theorem runM_found (h : MaxDegree G d) (nd : atoms.Nodup)
    (hands : List (Hand I)) (saturated : Bool) {t : Plan I} (e : findCover G atoms = some t) :
    let n := Fintype.card I
    let j := hands.length
    (runM G atoms hands saturated).steps ≤ degreeDiscovery n d + 2 +
      (if saturated then capCost n j else overhead n j + 2^(free G t.rings)*perWord n j) := by
  have hd := findM_degree G h nd
  have hl := rings_bound G atoms e
  simp only [runM,Meter.next,findM_out,e,Meter.localOp]
  cases saturated
  · have hc := (solveM_bound G t hands).trans (bareWork_mono hl)
    rw [bareWork_affine] at hc
    simp only [Bool.false_eq_true,if_false,overhead,perWord]
    omega
  · have hc := (solveCapM_steps G t hands).le.trans (capWork_mono hl)
    simp only [if_true,capCost]
    omega

assert_kernel_only degreeBudget_size
assert_kernel_only degree_four_discovery
assert_kernel_only degree_four_setup
assert_kernel_only poolM_degree
assert_kernel_only findM_degree
assert_kernel_only runM_degree
assert_kernel_only runM_found

end TetraStereo.Combinatorics.HexagonCage.Runtime
