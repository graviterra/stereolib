import PartnerArmDonorRecords
import TetraStereo.Examples.CumuleneRingExchange

/-! Arm exchange on the complete written molecule, including the generated hydrogens. -/
namespace PartnerArmExchange
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule PartnerRingTopology PartnerDepth.Molecules
open PartnerHydrogenInventory
open private shift twice from TetraStereo.Examples.CumuleneRingExchange
open private relabelBond from TetraStereo.Examples.CumuleneRingFamily
open private single from PartnerRingTopology
open private Block.counts from PartnerHydrogenInventory
open private count_length from PartnerHydrogenLeaves

abbrev width (n : Nat) := n+4
abbrev heavyCount (n : Nat) := 8*n+35
abbrev firstH (n : Nat) := heavyCount n+1

def exchange (n v : Nat) := if v < heavyCount n then shift 5 (width n) v
  else shift (firstH n) (2*width n) v

theorem involutive (n : Nat) : Function.Involutive (exchange n) := by
  intro v
  have low : v < heavyCount n → shift 5 (width n) v < heavyCount n := by
    dsimp [shift,heavyCount,width]; split_ifs <;> omega
  have high : ¬v < heavyCount n → ¬shift (firstH n) (2*width n) v < heavyCount n := by
    dsimp [shift,firstH,heavyCount,width]; split_ifs <;> omega
  by_cases hv : v < heavyCount n
  · simp [exchange,hv,low hv,twice]
  · simp [exchange,hv,high hv,twice]

private theorem fixCore (n v : Nat) (h : v < 5) : exchange n v = v := by
  dsimp [exchange,shift,width,heavyCount,firstH]; split_ifs <;> omega

private theorem fixOld (n v : Nat) (lo : 5+2*width n ≤ v) (hi : v < heavyCount n) : exchange n v = v := by
  dsimp [exchange,shift,firstH,heavyCount,width] at *; split_ifs <;> omega

private theorem flipC (n : Nat) (side : Bool) (i : Nat) (inside : i < width n) :
    exchange n (start n side+i) = start n (!side)+i := by
  cases side <;> dsimp [start,exchange,shift,width,heavyCount,firstH] at * <;> split_ifs <;> omega

private def hstart (n : Nat) (side : Bool) := firstH n + if side then 2*width n else 0

private theorem flipH (n : Nat) (side : Bool) (i : Nat) (inside : i < 2*width n) :
    exchange n (hstart n side+i) = hstart n (!side)+i := by
  cases side <;> dsimp [hstart,exchange,shift,firstH,heavyCount,width] at * <;> split_ifs <;> omega

private theorem fixLate (n v : Nat) (lo : firstH n+4*width n ≤ v) : exchange n v = v := by
  dsimp [firstH,heavyCount,width,exchange,shift] at *; split_ifs <;> omega

private theorem segment_map (f : Nat → Nat) (entry lo next steps : Nat) (cap : Option Nat)
    (fixed : f entry = entry) (body : ∀ j ≤ steps, f (lo+j) = next+j)
    (endCap : ∀ a ∈ cap, f a = a) :
    ((Segment.mk entry lo steps cap).bonds.map (relabelBond f)) = (Segment.mk entry next steps cap).bonds := by
  have first := body 0 (Nat.zero_le _)
  simp only [Nat.add_zero] at first
  cases cap with
  | none =>
    simp [Segment.bonds,relabelBond,single,fixed,first,List.range'_eq_map_range,List.map_map,Function.comp_def]
    intro j hj
    exact ⟨body j (by omega),by simpa [Nat.add_assoc] using body (j+1) (by omega)⟩
  | some v =>
    simp [Segment.bonds,relabelBond,single,fixed,first,List.range'_eq_map_range,List.map_map,Function.comp_def,
      body _ le_rfl,endCap v (by simp)]
    intro j hj
    exact ⟨body j (by omega),by simpa [Nat.add_assoc] using body (j+1) (by omega)⟩

theorem heavy_bonds_preserved (n : Nat) (once high : Bool) :
    ((skeleton n once high).bonds.map (relabelBond (exchange n))).Perm (skeleton n once high).bonds := by
  let ring (side : Bool) := (Segment.mk 0 (start n side) (n+3) (some 2)).bonds
  have flip (side : Bool) : ((ring side).map (relabelBond (exchange n))) = ring (!side) :=
    segment_map _ _ _ _ _ _ (fixCore n 0 (by decide)) (fun j hj => flipC n side j (by dsimp [width]; omega))
      (fun a ha => fixCore n a (by simpa using (show 2 = a by simpa using ha) ▸ (show 2 < 5 by decide)))
  let tail := (segments n).drop 2
  have fixed (s : Segment) (hs : s ∈ tail) :
      s.bonds.map (relabelBond (exchange n)) = s.bonds := by
    obtain ⟨p,l,d,cap⟩ := s
    apply segment_map
    · apply fixCore
      simp [tail,segments] at hs; rcases hs with h|h|h|h|h|h <;> omega
    · intro j hj
      apply fixOld <;> simp [tail,segments] at hs <;> rcases hs with h|h|h|h|h|h <;> cases h <;>
        dsimp [width,heavyCount] at * <;> omega
    · intro a ha
      apply fixCore
      simp [tail,segments] at hs; rcases hs with h|h|h|h|h|h <;> cases h <;> (simp_all <;> try omega)
  have rest : (tail.flatMap Segment.bonds).map (relabelBond (exchange n)) = tail.flatMap Segment.bonds := by
    rw [List.map_flatMap]; apply List.flatMap_congr; exact fixed
  let core : List RawBond := [⟨0,1,.double⟩,⟨3,4,if once then .single else .double⟩]
  have sameCore : core.map (relabelBond (exchange n)) = core := by
    simp [core,relabelBond,fixCore n 0 (by decide),fixCore n 1 (by decide),fixCore n 3 (by decide),fixCore n 4 (by decide)]
  rw [heavy_bonds]
  change ((core ++ (ring false ++ (ring true ++ tail.flatMap Segment.bonds))).map _).Perm _
  simp only [List.map_append,sameCore,flip,rest]
  exact ((List.perm_append_comm.append_right (tail.flatMap Segment.bonds)).append_left core) |>
    (fun h => by simpa only [List.append_assoc] using h)

private theorem alloc_append (a b : List Nat) (v h : Nat) :
    allocated v h (a++b) = allocated v h a ++ allocated (v+a.length) (h+a.sum) b := by
  induction a generalizing v h with
  | nil => simp [allocated]
  | cons x xs ih => simp [allocated,ih,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem batch_flip (n : Nat) (side : Bool) (i : Nat) (hi : i < width n) :
    (batch (start n side+i) (hstart n side+2*i) 2).map (relabelBond (exchange n)) =
      batch (start n (!side)+i) (hstart n (!side)+2*i) 2 := by
  simp only [batch,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro j hj
  have le := List.mem_range.mp hj
  simp [relabelBond,flipC n side i hi,Nat.add_assoc,flipH n side (2*i+j) (by omega)]

private theorem allocated_flip (n : Nat) (side : Bool) (i k : Nat) (lim : i+k ≤ width n) :
    (allocated (start n side+i) (hstart n side+2*i) (List.replicate k 2)).map (relabelBond (exchange n)) =
      allocated (start n (!side)+i) (hstart n (!side)+2*i) (List.replicate k 2) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ,allocated,List.map_append,batch_flip n side i (by omega)]
    convert congrArg (batch (start n (!side)+i) (hstart n (!side)+2*i) 2 ++ ·) (ih (i+1) (by omega)) using 1

private theorem tail_fixed (n : Nat) (counts : List Nat) (v h : Nat)
    (old : 5+2*width n ≤ v) (endOld : v+counts.length ≤ heavyCount n) (fresh : firstH n+4*width n ≤ h) :
    (allocated v h counts).map (relabelBond (exchange n)) = allocated v h counts := by
  induction counts generalizing v h with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.length_cons] at endOld
    simp only [allocated,List.map_append,ih (v+1) (h+k) (by omega) (by omega) (by omega)]
    congr 1
    simp only [batch,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro j _
    simp [relabelBond,fixOld n v old (by omega),fixLate n (h+j) (by omega)]

private theorem hydrogen_bonds (n : Nat) (once high : Bool) :
    let all := allocated 0 (heavyCount n) (counts n once high)
    (all.map (relabelBond (exchange n))).Perm all := by
  let k := width n
  let block := List.replicate k 2
  let initial := [0,0,1,0,0]
  obtain ⟨tail,layout⟩ : ∃ tail, counts n once high = initial ++ (block ++ (block ++ tail)) := by
    let extra := List.replicate (2*k+1) 2
    have split : List.replicate (4*(n+4)+1) 2 = block ++ (block ++ extra) := by
      simp [block,extra,k,width]; omega
    simp only [counts,blocks,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,Block.counts,
      List.nil_append,List.append_assoc,split]
    exact ⟨_,rfl⟩
  have length := count_length n once high
  rw [layout] at length
  have endOld : 5+2*k+tail.length = heavyCount n := by simp [initial,block] at length; dsimp [heavyCount]; omega
  let run := fun side => allocated (start n side) (hstart n side) block
  let remaining := allocated (5+2*k) (firstH n+4*k) tail
  let one : List RawBond := [⟨2,heavyCount n,.single⟩]
  have written : allocated 0 (heavyCount n) (counts n once high) = one ++ (run false ++ (run true ++ remaining)) := by
    rw [layout,alloc_append,alloc_append,alloc_append]
    simp [initial,allocated,batch,List.range_succ,one,run,remaining,hstart,start,firstH,block,k,width,Nat.add_assoc];
      congr 2 <;> omega
  have flip (side : Bool) : (run side).map (relabelBond (exchange n)) = run (!side) := by
    simpa [run,block,k] using allocated_flip n side 0 k (by simp [k])
  have fixed : remaining.map (relabelBond (exchange n)) = remaining := tail_fixed n tail _ _ le_rfl (by omega) le_rfl
  have fixH : exchange n (heavyCount n) = heavyCount n := by
    simp [exchange,shift,firstH,width,heavyCount]; omega
  have head : one.map (relabelBond (exchange n)) = one := by simp [one,relabelBond,fixH,fixCore n 2 (by decide)]
  dsimp only
  rw [written]; simp only [List.map_append,head,flip,fixed]
  simpa only [List.append_assoc] using ((List.perm_append_comm (l₁ := run true) (l₂ := run false)).append_right remaining).append_left one

/-- The simultaneous arm and hydrogen exchange preserves every directed
bond record with order and multiplicity on the expanded molecule. -/
theorem exchange_bonds (n : Nat) (once high : Bool) :
    let m := molecularGraph n once high
    (m.bonds.map (relabelBond (exchange n))).Perm m.bonds := by
  intro m
  have raw := family_bonds n once high
  exact (raw.map _).trans (by rw [List.map_append]; exact
    ((heavy_bonds_preserved n once high).append (hydrogen_bonds n once high)).trans raw.symm)

end PartnerArmExchange
assert_kernel_only PartnerArmExchange.involutive
assert_kernel_only PartnerArmExchange.exchange_bonds
