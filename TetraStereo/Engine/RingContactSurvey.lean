import TetraStereo.Engine.RingContactConflict

/-!
# Largest simultaneously admissible subsets of the 33 experimental distances

Sternberg and Witter, Molecules 27 (2022), supplementary Table S3
(doi:10.3390/molecules27227987), data attributed to Kolmer et al.
Treat estimates as hard half widths, use five equiparametric records
with arbitrary nonnegative scaled masses, and allow all five methylene
label swaps (shared across records). Indexing and coordinates are defined
in RingStrychnine. Each tree uses the kernel-checked conflict rule.
-/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
namespace TetraStereo.Engine.RingContactSurvey
open RingContactConflict
abbrev Swaps := Bool × Bool × Bool × Bool × Bool

/-- Table S3, source order from zero. Swap flags are C15, C18, C20, C23, C11. -/
def obs (s : Swaps) : Nat → Band
  | 0 => ⟨25, (if s.1 then 46 else 45), 3734, 110⟩ -- H1 / H15a
  | 1 => ⟨24, (if s.2.1 then 38 else 39), 2147, 50⟩ -- H8 / H18b
  | 2 => ⟨24, (if s.1 then 46 else 45), 4220, 110⟩ -- H8 / H15a
  | 3 => ⟨24, 33, 2914, 110⟩ -- H8 / H13
  | 4 => ⟨24, 31, 3480, 110⟩ -- H8 / H12
  | 5 => ⟨24, (if s.2.2.2.2 then 30 else 29), 2536, 50⟩ -- H8 / H11b
  | 6 => ⟨43, (if s.2.1 then 38 else 39), 3780, 110⟩ -- H16 / H18b
  | 7 => ⟨43, (if s.2.1 then 39 else 38), 3611, 110⟩ -- H16 / H18a
  | 8 => ⟨43, (if s.1 then 46 else 45), 2464, 50⟩ -- H16 / H15a
  | 9 => ⟨43, (if s.1 then 45 else 46), 2475, 50⟩ -- H16 / H15b
  | 10 => ⟨43, 33, 3872, 110⟩ -- H16 / H13
  | 11 => ⟨43, (if s.2.2.1 then 35 else 34), 3320, 110⟩ -- H16 / H20a
  | 12 => ⟨43, (if s.2.2.1 then 34 else 35), 3959, 110⟩ -- H16 / H20b
  | 13 => ⟨(if s.2.1 then 38 else 39), (if s.2.1 then 39 else 38), 1691, 50⟩ -- H18b / H18a
  | 14 => ⟨(if s.2.1 then 38 else 39), (if s.2.2.1 then 34 else 35), 2343, 50⟩ -- H18b / H20b
  | 15 => ⟨(if s.2.1 then 39 else 38), (if s.2.2.1 then 34 else 35), 2748, 50⟩ -- H18a / H20b
  | 16 => ⟨(if s.1 then 46 else 45), 42, 2493, 50⟩ -- H15a / H14
  | 17 => ⟨(if s.1 then 46 else 45), 33, 2188, 50⟩ -- H15a / H13
  | 18 => ⟨(if s.1 then 45 else 46), 42, 2423, 50⟩ -- H15b / H14
  | 19 => ⟨(if s.1 then 45 else 46), (if s.2.2.1 then 35 else 34), 2186, 50⟩ -- H15b / H20a
  | 20 => ⟨42, 33, 2251, 50⟩ -- H14 / H13
  | 21 => ⟨33, 31, 2244, 50⟩ -- H13 / H12
  | 22 => ⟨33, (if s.2.2.2.2 then 30 else 29), 3788, 110⟩ -- H13 / H11b
  | 23 => ⟨(if s.2.2.1 then 35 else 34), (if s.2.2.1 then 34 else 35), 1781, 50⟩ -- H20a / H20b
  | 24 => ⟨(if s.2.2.1 then 34 else 35), 41, 2306, 50⟩ -- H20b / H22
  | 25 => ⟨(if s.2.2.1 then 34 else 35), (if s.2.2.2.1 then 40 else 32), 4774, 110⟩ -- H20b / H23b
  | 26 => ⟨41, (if s.2.2.2.1 then 40 else 32), 2370, 50⟩ -- H22 / H23b
  | 27 => ⟨41, (if s.2.2.2.1 then 32 else 40), 2858, 110⟩ -- H22 / H23a
  | 28 => ⟨(if s.2.2.2.1 then 40 else 32), (if s.2.2.2.2 then 30 else 29), 3596, 110⟩ -- H23b / H11b
  | 29 => ⟨(if s.2.2.2.1 then 32 else 40), 31, 2232, 50⟩ -- H23a / H12
  | 30 => ⟨(if s.2.2.2.1 then 32 else 40), (if s.2.2.2.2 then 30 else 29), 4254, 110⟩ -- H23a / H11b
  | 31 => ⟨31, (if s.2.2.2.2 then 30 else 29), 2959, 110⟩ -- H12 / H11b
  | 32 => ⟨(if s.2.2.2.2 then 30 else 29), (if s.2.2.2.2 then 29 else 30), 1795, 50⟩ -- H11b / H11a
  | _ => ⟨0,0,0,0⟩

def panel (s : Swaps) : Panel := fun i => row (obs s i)

def optimum : Swaps := ⟨true,false,false,false,false⟩

def masks : List (List Nat) :=
  [[1, 2, 9, 14, 20, 22, 23, 25, 30, 32],
   [1, 2, 14, 20, 22, 23, 25, 28, 30, 32],
   [1, 2, 7, 20, 22, 23, 25, 28, 30, 32],
   [1, 2, 9, 20, 22, 23, 25, 28, 30, 32],
   [1, 2, 13, 14, 20, 22, 25, 28, 30, 32],
   [1, 2, 20, 22, 23, 25, 28, 29, 30, 32],
   [1, 2, 15, 20, 23, 25, 28, 29, 30, 32]]

def t0 : Tree :=
  (.split 19
  (.force 0 [(0,false,100000),(19,true,100001)]
  (.force 2 [(2,false,100000),(19,true,100001)]
  (.force 3 [(3,false,100000),(19,true,100001)]
  (.force 4 [(4,false,100000),(19,true,100001)]
  (.force 5 [(5,false,100000),(19,true,100001)]
  (.force 6 [(6,false,100000),(19,true,100001)]
  (.force 7 [(7,false,100000),(19,true,100001)]
  (.force 8 [(8,false,100000),(19,true,100001)]
  (.force 9 [(9,false,100000),(19,true,100001)]
  (.force 10 [(10,false,100000),(19,true,100001)]
  (.force 11 [(11,false,100000),(19,true,100001)]
  .done)))))))))))
  (.split 17
  (.force 0 [(0,false,100000),(17,true,100001)]
  (.force 2 [(2,false,100000),(17,true,100001)]
  (.force 3 [(3,false,100000),(17,true,100001)]
  (.force 4 [(4,false,100000),(17,true,100001)]
  (.force 5 [(5,false,100000),(17,true,100001)]
  (.force 6 [(6,false,100000),(17,true,100001)]
  (.force 7 [(7,false,100000),(17,true,100001)]
  (.force 8 [(8,false,100000),(17,true,100001)]
  (.force 9 [(9,false,100000),(17,true,100001)]
  (.force 10 [(10,false,100000),(17,true,100001)]
  .done))))))))))
  (.split 0
  (.force 2 [(2,false,100000),(0,true,100001)]
  (.force 3 [(3,false,100000),(0,true,100001)]
  (.force 4 [(4,false,100000),(0,true,100001)]
  (.force 5 [(5,false,100000),(0,true,100001)]
  (.force 6 [(6,false,100000),(0,true,100001)]
  (.force 7 [(7,false,100000),(0,true,100001)]
  (.force 8 [(8,false,100000),(0,true,100001)]
  (.force 9 [(9,false,100000),(0,true,100001)]
  (.force 10 [(10,false,100000),(0,true,100001)]
  .done)))))))))
  (.split 20
  (.force 7 [(7,false,100000),(20,true,100001)]
  (.force 22 [(22,false,100000),(20,true,100001)]
  (.force 23 [(23,false,100000),(20,true,100001)]
  (.force 25 [(25,false,100000),(20,true,100001)]
  (.force 26 [(26,false,100000),(20,true,100001)]
  (.force 30 [(30,false,100000),(20,true,100001)]
  (.force 31 [(31,false,100000),(20,true,100001)]
  (.force 32 [(32,false,100000),(20,true,100001)]
  .done))))))))
  (.split 2
  (.force 7 [(7,false,100000),(2,true,100001)]
  (.force 8 [(8,false,100000),(2,true,100001)]
  (.force 9 [(9,false,100000),(2,true,100001)]
  (.force 16 [(16,false,100000),(2,true,100001)]
  (.force 22 [(22,false,100000),(2,true,100001)]
  (.force 23 [(23,false,100000),(2,true,100001)]
  (.force 24 [(24,false,100000),(2,true,100001)]
  .done)))))))
  (.split 1
  (.force 7 [(7,false,100000),(1,true,100001)]
  (.force 22 [(22,false,100000),(1,true,100001)]
  (.force 23 [(23,false,100000),(1,true,100001)]
  (.force 25 [(25,false,100000),(1,true,100001)]
  (.force 30 [(30,false,100000),(1,true,100001)]
  (.force 32 [(32,false,100000),(1,true,100001)]
  .done))))))
  (.split 25
  (.force 4 [(25,false,100000),(4,true,100001)]
  (.force 10 [(25,false,100000),(10,true,100001)]
  (.force 12 [(25,false,100000),(12,true,100001)]
  (.force 13 [(25,false,100000),(13,true,100001)]
  (.force 15 [(25,false,100000),(15,true,100001)]
  .done)))))
  (.split 18
  (.force 9 [(9,false,100000),(18,true,100001)]
  (.force 16 [(16,false,100000),(18,true,100001)]
  (.force 22 [(22,false,100000),(18,true,100001)]
  (.force 23 [(23,false,100000),(18,true,100001)]
  .done))))
  (.split 28
  (.split 32
  (.force 21 [(21,true,51),(28,false,2),(32,false,47)]
  (.force 5 [(5,true,51),(28,false,3),(32,false,46)]
  (.split 15
  (.force 14 [(14,true,261),(15,true,243),(28,false,2),(32,false,494)]
  .done)
  .done)))
  (.split 23
  (.force 13 [(23,false,100000),(13,true,100001)]
  (.force 5 [(5,true,5028),(23,false,4688),(28,false,284)]
  .done))
  (.split 22
  (.split 26
  (.force 21 [(21,true,51),(22,false,23),(26,false,24),(28,false,3)]
  .done)
  .done)
  .done)))
  (.split 30
  (.force 5 [(30,false,100000),(5,true,100001)]
  (.split 32
  (.split 15
  (.force 21 [(15,true,137),(21,true,369),(30,false,215),(32,false,279)]
  .done)
  .done)
  .done))
  (.split 23
  (.force 13 [(23,false,100000),(13,true,100001)]
  .done)
  .done)))))))))))

theorem v0 : check (panel ⟨false,false,false,false,false⟩) [] t0 [] [] = true := by decide +kernel

def t1 : Tree :=
  (.split 20
  (.force 2 [(2,false,100000),(20,true,100001)]
  (.force 7 [(7,false,100000),(20,true,100001)]
  (.force 8 [(8,false,100000),(20,true,100001)]
  (.force 9 [(9,false,100000),(20,true,100001)]
  (.force 16 [(16,false,100000),(20,true,100001)]
  (.force 18 [(18,false,100000),(20,true,100001)]
  (.force 22 [(22,false,100000),(20,true,100001)]
  (.force 23 [(23,false,100000),(20,true,100001)]
  (.force 25 [(25,false,100000),(20,true,100001)]
  (.force 26 [(26,false,100000),(20,true,100001)]
  (.force 30 [(30,false,100000),(20,true,100001)]
  .done)))))))))))
  (.split 1
  (.force 2 [(2,false,100000),(1,true,100001)]
  (.force 7 [(7,false,100000),(1,true,100001)]
  (.force 8 [(8,false,100000),(1,true,100001)]
  (.force 9 [(9,false,100000),(1,true,100001)]
  (.force 19 [(19,false,100000),(1,true,100001)]
  (.force 22 [(22,false,100000),(1,true,100001)]
  (.force 23 [(23,false,100000),(1,true,100001)]
  (.force 25 [(25,false,100000),(1,true,100001)]
  (.force 30 [(30,false,100000),(1,true,100001)]
  (.force 32 [(32,false,100000),(1,true,100001)]
  .done))))))))))
  (.split 25
  (.force 4 [(25,false,100000),(4,true,100001)]
  (.force 10 [(25,false,100000),(10,true,100001)]
  (.force 12 [(25,false,100000),(12,true,100001)]
  (.force 13 [(25,false,100000),(13,true,100001)]
  (.force 15 [(25,false,100000),(15,true,100001)]
  (.force 16 [(25,false,100000),(16,true,100001)]
  (.force 24 [(25,false,100000),(24,true,100001)]
  (.split 28
  (.split 21
  (.force 32 [(21,true,51),(28,false,2),(32,false,47)]
  (.force 9 [(9,false,4792),(21,true,5006),(28,false,202)]
  .done))
  (.split 5
  (.force 30 [(30,false,100000),(5,true,100001)]
  .done)
  .done))
  (.split 30
  (.force 5 [(30,false,100000),(5,true,100001)]
  .done)
  .done)))))))))
  (.split 28
  (.split 21
  (.force 32 [(21,true,51),(28,false,2),(32,false,47)]
  (.force 9 [(9,false,4792),(21,true,5006),(28,false,202)]
  (.force 23 [(21,true,503),(23,false,479),(28,false,18)]
  (.split 26
  (.force 22 [(21,true,51),(22,false,23),(26,false,24),(28,false,3)]
  (.force 30 [(21,true,504),(26,false,183),(28,false,4),(30,false,309)]
  (.split 2
  (.force 12 [(2,false,100000),(12,true,100001)]
  (.force 15 [(2,false,100000),(15,true,100001)]
  (.split 19
  (.force 13 [(2,false,485),(13,true,351),(19,true,162),(28,false,1)]
  .done)
  .done)))
  (.split 14
  (.split 8
  (.force 7 [(7,false,683),(8,false,2432),(14,true,5008),(26,false,1812),(28,false,64)]
  (.force 5 [(5,true,2269),(8,false,4833),(14,true,2747),(28,false,151)]
  .done))
  (.split 31
  (.split 7
  (.force 5 [(5,true,625),(7,false,322),(14,true,4380),(28,false,120),(31,false,4552)]
  .done)
  .done)
  .done))
  .done))))
  (.split 2
  (.force 12 [(2,false,100000),(12,true,100001)]
  (.force 15 [(2,false,100000),(15,true,100001)]
  (.split 19
  (.force 13 [(2,false,485),(13,true,351),(19,true,162),(28,false,1)]
  (.force 22 [(19,true,3619),(21,true,1405),(22,false,4901),(28,false,75)]
  .done))
  (.split 5
  (.force 30 [(30,false,100000),(5,true,100001)]
  .done)
  .done))))
  (.split 22
  (.force 19 [(19,true,3619),(21,true,1405),(22,false,4901),(28,false,75)]
  (.split 5
  (.force 30 [(30,false,100000),(5,true,100001)]
  (.force 14 [(5,true,37),(14,true,16),(22,false,45),(28,false,3)]
  .done))
  (.split 10
  (.force 7 [(7,false,204),(10,true,504),(22,false,287),(28,false,5)]
  .done)
  .done)))
  (.split 5
  (.force 30 [(30,false,100000),(5,true,100001)]
  (.split 14
  (.force 8 [(5,true,2269),(8,false,4833),(14,true,2747),(28,false,151)]
  .done)
  .done))
  (.split 30
  (.split 10
  (.force 7 [(7,false,988),(10,true,4890),(28,true,136),(30,false,3986)]
  .done)
  .done)
  .done))))))))
  (.split 5
  (.force 30 [(30,false,100000),(5,true,100001)]
  (.force 32 [(5,true,51),(28,false,3),(32,false,46)]
  (.force 9 [(5,true,5004),(9,false,4707),(28,false,288)]
  (.force 23 [(5,true,5028),(23,false,4688),(28,false,284)]
  (.split 22
  (.force 14 [(5,true,37),(14,true,16),(22,false,45),(28,false,3)]
  (.force 13 [(5,true,351),(13,true,168),(22,false,457),(28,false,25)]
  (.split 26
  (.force 29 [(5,true,195),(22,false,405),(26,false,92),(29,true,308)]
  .done)
  .done)))
  (.split 2
  (.force 12 [(2,false,100000),(12,true,100001)]
  (.force 15 [(2,false,100000),(15,true,100001)]
  .done))
  (.split 14
  (.force 8 [(5,true,2269),(8,false,4833),(14,true,2747),(28,false,151)]
  .done)
  .done)))))))
  (.split 10
  (.split 7
  (.force 30 [(7,false,988),(10,true,4890),(28,true,136),(30,false,3986)]
  (.force 22 [(7,false,204),(10,true,504),(22,false,287),(28,false,5)]
  (.force 32 [(7,false,19),(10,true,503),(28,false,6),(32,false,472)]
  (.split 2
  (.force 12 [(2,false,100000),(12,true,100001)]
  (.force 15 [(2,false,100000),(15,true,100001)]
  (.split 19
  (.force 4 [(2,false,47),(4,true,36),(7,false,1),(10,true,7),(19,true,9)]
  .done)
  .done)))
  (.split 14
  (.force 9 [(7,false,80),(9,false,412),(10,true,94),(14,true,409),(28,false,5)]
  (.split 23
  (.force 13 [(23,false,100000),(13,true,100001)]
  .done)
  .done))
  (.split 23
  (.force 13 [(23,false,100000),(13,true,100001)]
  .done)
  .done))))))
  (.split 15
  (.force 2 [(2,false,100000),(15,true,100001)]
  (.split 22
  (.force 32 [(10,true,377),(15,true,130),(22,false,238),(28,false,4),(32,false,250)]
  (.force 23 [(10,true,389),(15,true,118),(22,false,283),(23,false,205),(28,false,4)]
  (.force 9 [(9,false,235),(10,true,354),(15,true,150),(22,false,257),(28,false,4)]
  (.force 26 [(10,true,13),(15,true,488),(22,false,401),(26,false,97)]
  .done))))
  (.split 30
  (.force 23 [(10,true,41),(15,true,8),(23,false,9),(28,true,1),(30,false,40)]
  (.force 26 [(10,true,416),(15,true,72),(26,false,61),(28,true,15),(30,false,436)]
  (.force 32 [(10,true,405),(15,true,87),(28,true,13),(30,false,370),(32,false,126)]
  .done)))
  (.split 32
  (.force 14 [(14,true,261),(15,true,243),(28,false,2),(32,false,494)]
  (.split 13
  (.force 23 [(23,false,100000),(13,true,100001)]
  .done)
  .done))
  (.split 23
  (.force 13 [(23,false,100000),(13,true,100001)]
  .done)
  .done)))))
  (.split 2
  (.force 12 [(2,false,100000),(12,true,100001)]
  (.split 13
  (.force 23 [(23,false,100000),(13,true,100001)]
  (.force 19 [(2,false,485),(10,true,28),(13,true,333),(19,true,152),(28,false,2)]
  (.force 0 [(0,true,177),(2,false,482),(10,true,241),(13,true,96),(28,false,5)]
  .done)))
  (.split 0
  (.force 24 [(0,true,151),(2,false,483),(10,true,184),(24,true,177),(28,false,5)]
  (.split 32
  (.force 30 [(0,true,1127),(10,true,3786),(28,true,116),(30,false,3579),(32,false,1391)]
  .done)
  .done))
  (.split 22
  (.split 19
  (.force 32 [(10,true,302),(19,true,203),(22,false,389),(28,false,5),(32,false,100)]
  .done)
  .done)
  .done))))
  (.split 22
  (.split 19
  (.force 32 [(10,true,302),(19,true,203),(22,false,389),(28,false,5),(32,false,100)]
  (.force 23 [(10,true,31),(19,true,20),(22,false,40),(23,false,9),(28,false,1)]
  (.force 26 [(10,true,312),(19,true,193),(22,false,426),(26,false,64),(28,false,6)]
  .done)))
  (.split 32
  (.force 0 [(0,true,17),(10,true,34),(22,false,23),(28,false,1),(32,false,26)]
  (.split 23
  (.force 13 [(23,false,100000),(13,true,100001)]
  .done)
  .done))
  (.split 23
  (.force 13 [(23,false,100000),(13,true,100001)]
  .done)
  .done)))
  (.split 13
  (.force 23 [(23,false,100000),(13,true,100001)]
  (.split 32
  (.split 30
  (.force 0 [(0,true,69),(13,true,436),(28,false,1),(30,false,6),(32,false,488)]
  .done)
  .done)
  .done))
  (.split 32
  (.split 30
  (.force 0 [(0,true,1127),(10,true,3786),(28,true,116),(30,false,3579),(32,false,1391)]
  .done)
  .done)
  .done))))))
  (.split 2
  (.force 12 [(2,false,100000),(12,true,100001)]
  (.force 15 [(2,false,100000),(15,true,100001)]
  (.split 13
  (.force 23 [(23,false,100000),(13,true,100001)]
  (.force 19 [(2,false,485),(13,true,351),(19,true,162),(28,false,1)]
  (.split 7
  (.split 32
  (.force 27 [(7,false,9),(13,true,504),(27,false,8),(32,false,479)]
  .done)
  .done)
  .done)))
  (.split 7
  (.split 14
  (.split 19
  (.force 27 [(2,false,37),(7,false,5),(14,true,35),(19,true,16),(27,false,7)]
  (.force 9 [(7,false,81),(9,false,412),(14,true,464),(19,true,39),(28,false,4)]
  .done))
  (.split 26
  (.force 9 [(7,false,87),(9,false,317),(14,true,504),(26,false,87),(28,false,6)]
  .done)
  .done))
  (.split 24
  (.force 19 [(2,false,482),(7,false,3),(19,true,86),(24,true,425),(28,false,4)]
  .done)
  .done))
  (.split 19
  (.split 24
  (.force 0 [(0,true,27),(2,false,485),(19,true,79),(24,true,405),(28,false,4)]
  .done)
  .done)
  .done)))))
  (.split 14
  (.split 32
  (.force 15 [(14,true,261),(15,true,243),(28,false,2),(32,false,494)]
  (.split 7
  (.force 4 [(4,true,31),(7,false,4),(14,true,19),(32,false,45)]
  (.split 13
  (.force 23 [(23,false,100000),(13,true,100001)]
  (.force 27 [(7,false,9),(13,true,504),(27,false,8),(32,false,479)]
  .done))
  (.split 26
  (.force 9 [(7,false,87),(9,false,317),(14,true,504),(26,false,87),(28,false,6)]
  .done)
  .done)))
  (.split 13
  (.force 23 [(23,false,100000),(13,true,100001)]
  (.split 30
  (.force 0 [(0,true,69),(13,true,436),(28,false,1),(30,false,6),(32,false,488)]
  .done)
  .done))
  (.split 22
  (.force 19 [(14,true,168),(19,true,336),(22,false,402),(28,false,4),(32,false,91)]
  .done)
  .done))))
  (.split 7
  (.split 26
  (.force 9 [(7,false,87),(9,false,317),(14,true,504),(26,false,87),(28,false,6)]
  (.force 8 [(7,false,683),(8,false,2432),(14,true,5008),(26,false,1812),(28,false,64)]
  (.force 30 [(7,false,728),(14,true,5028),(26,false,2565),(28,true,16),(30,false,1662)]
  .done)))
  (.split 23
  (.force 13 [(23,false,100000),(13,true,100001)]
  (.force 29 [(7,false,64),(14,true,429),(23,false,432),(29,true,74)]
  .done))
  (.split 9
  (.force 19 [(7,false,81),(9,false,412),(14,true,464),(19,true,39),(28,false,4)]
  .done)
  .done)))
  (.split 23
  (.force 13 [(23,false,100000),(13,true,100001)]
  (.split 22
  (.force 15 [(14,true,262),(15,true,244),(22,false,175),(23,false,318),(28,false,2)]
  .done)
  .done))
  (.split 26
  (.split 22
  (.force 15 [(14,true,2647),(15,true,2391),(22,false,2631),(26,false,2277),(28,false,54)]
  .done)
  .done)
  .done))))
  (.split 13
  (.force 23 [(23,false,100000),(13,true,100001)]
  (.split 32
  (.split 7
  (.force 27 [(7,false,9),(13,true,504),(27,false,8),(32,false,479)]
  (.force 19 [(7,false,7),(13,true,480),(19,true,26),(28,false,1),(32,false,487)]
  .done))
  (.split 22
  (.force 19 [(13,true,414),(19,true,91),(22,false,88),(28,false,1),(32,false,406)]
  .done)
  .done))
  (.split 26
  (.split 22
  (.force 15 [(13,true,489),(15,true,13),(22,false,191),(26,false,301),(28,false,6)]
  .done)
  .done)
  .done)))
  (.split 32
  (.split 22
  (.split 15
  (.force 24 [(15,true,34),(22,false,100),(24,true,470),(28,false,4),(32,false,393)]
  (.force 4 [(4,true,418),(15,true,84),(22,false,97),(28,true,1),(32,false,399)]
  .done))
  (.split 7
  (.split 4
  (.force 24 [(4,true,319),(7,false,12),(22,false,67),(24,true,184),(32,false,417)]
  .done)
  .done)
  .done))
  (.split 30
  (.split 7
  (.force 4 [(4,true,4967),(7,false,138),(28,true,55),(30,false,924),(32,false,3916)]
  .done)
  .done)
  .done))
  (.split 24
  (.split 23
  (.split 22
  (.split 15
  (.force 4 [(4,true,31),(15,true,5),(22,false,16),(23,false,33),(24,true,14)]
  .done)
  .done)
  .done)
  .done)
  .done))))))))
  (.split 30
  (.force 5 [(30,false,100000),(5,true,100001)]
  (.split 21
  (.split 32
  (.force 15 [(15,true,137),(21,true,369),(30,false,215),(32,false,279)]
  (.force 19 [(19,true,87),(21,true,418),(30,false,264),(32,false,231)]
  (.split 10
  (.force 26 [(10,true,84),(21,true,421),(26,false,165),(30,false,330)]
  (.force 23 [(10,true,24),(21,true,27),(23,false,1),(30,false,21),(32,false,28)]
  (.force 7 [(7,false,20),(10,true,504),(30,false,346),(32,false,130)]
  (.split 2
  (.force 12 [(2,false,100000),(12,true,100001)]
  .done)
  .done))))
  (.split 7
  (.force 4 [(4,true,436),(7,false,10),(21,true,67),(32,false,487)]
  (.split 14
  (.force 26 [(7,false,4),(14,true,33),(21,true,18),(26,false,24),(30,false,22)]
  (.split 23
  (.force 13 [(23,false,100000),(13,true,100001)]
  .done)
  .done))
  (.split 13
  (.force 23 [(23,false,100000),(13,true,100001)]
  .done)
  .done)))
  (.split 23
  (.force 13 [(23,false,100000),(13,true,100001)]
  (.split 12
  (.force 2 [(2,false,100000),(12,true,100001)]
  .done)
  .done))
  (.split 12
  (.force 2 [(2,false,100000),(12,true,100001)]
  .done)
  .done))))))
  (.split 10
  (.force 26 [(10,true,84),(21,true,421),(26,false,165),(30,false,330)]
  (.split 2
  (.force 12 [(2,false,100000),(12,true,100001)]
  (.force 15 [(2,false,100000),(15,true,100001)]
  (.force 19 [(2,false,32),(10,true,24),(19,true,8),(21,true,19),(30,false,17)]
  (.split 7
  (.force 22 [(7,false,18),(10,true,50),(22,false,23),(30,false,8)]
  .done)
  .done))))
  (.split 23
  (.force 13 [(23,false,100000),(13,true,100001)]
  (.force 22 [(10,true,27),(21,true,24),(22,false,7),(23,false,23),(30,false,20)]
  (.force 15 [(15,true,83),(21,true,423),(23,false,237),(30,false,257)]
  .done)))
  (.split 9
  (.force 7 [(7,false,4),(9,false,265),(10,true,221),(21,true,283),(30,false,227)]
  (.force 15 [(9,false,269),(10,true,199),(15,true,14),(21,true,291),(30,false,227)]
  .done))
  (.split 22
  (.force 7 [(7,false,18),(10,true,50),(22,false,23),(30,false,8)]
  .done)
  .done)))))
  (.split 2
  (.force 12 [(2,false,100000),(12,true,100001)]
  (.force 15 [(2,false,100000),(15,true,100001)]
  (.split 19
  (.force 13 [(2,false,46),(13,true,32),(19,true,16),(21,true,3),(30,false,3)]
  (.force 14 [(2,false,33),(14,true,13),(19,true,17),(21,true,21),(30,false,16)]
  .done))
  (.split 23
  (.force 13 [(23,false,100000),(13,true,100001)]
  .done)
  .done))))
  (.split 23
  (.force 13 [(23,false,100000),(13,true,100001)]
  (.force 15 [(15,true,83),(21,true,423),(23,false,237),(30,false,257)]
  (.split 26
  (.force 19 [(19,true,35),(21,true,469),(26,false,152),(30,false,344)]
  .done)
  .done)))
  (.split 26
  (.force 19 [(19,true,35),(21,true,469),(26,false,152),(30,false,344)]
  (.split 14
  (.force 7 [(7,false,4),(14,true,33),(21,true,18),(26,false,24),(30,false,22)]
  .done)
  .done))
  (.split 14
  (.split 9
  (.force 19 [(9,false,270),(14,true,100),(19,true,84),(21,true,319),(30,false,227)]
  .done)
  .done)
  .done))))))
  (.split 2
  (.force 12 [(2,false,100000),(12,true,100001)]
  (.force 15 [(2,false,100000),(15,true,100001)]
  (.split 10
  (.split 7
  (.force 22 [(7,false,18),(10,true,50),(22,false,23),(30,false,8)]
  (.force 32 [(7,false,20),(10,true,504),(30,false,346),(32,false,130)]
  (.split 19
  (.force 4 [(2,false,47),(4,true,36),(7,false,1),(10,true,7),(19,true,9)]
  .done)
  .done)))
  (.split 19
  (.force 22 [(10,true,22),(19,true,29),(22,false,42),(30,false,8)]
  (.force 13 [(2,false,46),(10,true,5),(13,true,31),(19,true,15),(30,false,3)]
  .done))
  (.split 23
  (.force 13 [(23,false,100000),(13,true,100001)]
  .done)
  .done)))
  (.split 13
  (.force 23 [(23,false,100000),(13,true,100001)]
  (.split 7
  (.split 19
  (.force 4 [(2,false,48),(4,true,21),(13,true,17),(19,true,13)]
  .done)
  .done)
  .done))
  (.split 7
  (.split 14
  (.split 26
  (.force 22 [(7,false,74),(14,true,505),(22,false,25),(26,false,264),(30,false,133)]
  .done)
  .done)
  .done)
  .done)))))
  (.split 7
  (.split 10
  (.force 22 [(7,false,18),(10,true,50),(22,false,23),(30,false,8)]
  (.force 32 [(7,false,20),(10,true,504),(30,false,346),(32,false,130)]
  (.split 23
  (.force 13 [(23,false,100000),(13,true,100001)]
  (.split 14
  (.force 29 [(7,false,64),(14,true,429),(23,false,432),(29,true,74)]
  .done)
  .done))
  (.split 14
  (.split 9
  (.force 26 [(7,false,77),(9,false,93),(14,true,504),(26,false,208),(30,false,118)]
  .done)
  .done)
  .done))))
  (.split 14
  (.split 32
  (.force 4 [(4,true,31),(7,false,4),(14,true,19),(32,false,45)]
  (.force 15 [(14,true,26),(15,true,24),(30,false,16),(32,false,33)]
  (.split 23
  (.force 13 [(23,false,100000),(13,true,100001)]
  .done)
  .done)))
  (.split 23
  (.force 13 [(23,false,100000),(13,true,100001)]
  (.force 29 [(7,false,64),(14,true,429),(23,false,432),(29,true,74)]
  .done))
  (.split 26
  (.force 22 [(7,false,74),(14,true,505),(22,false,25),(26,false,264),(30,false,133)]
  .done)
  .done)))
  (.split 13
  (.force 23 [(23,false,100000),(13,true,100001)]
  (.split 32
  (.force 27 [(7,false,9),(13,true,504),(27,false,8),(32,false,479)]
  .done)
  .done))
  (.split 24
  (.split 22
  (.split 4
  (.force 32 [(4,true,319),(7,false,12),(22,false,67),(24,true,184),(32,false,417)]
  .done)
  .done)
  .done)
  .done))))
  (.split 13
  (.force 23 [(23,false,100000),(13,true,100001)]
  (.split 15
  (.split 32
  (.force 27 [(13,true,453),(15,true,52),(27,false,9),(32,false,486)]
  (.force 14 [(14,true,26),(15,true,24),(30,false,16),(32,false,33)]
  .done))
  (.split 22
  (.split 10
  (.force 19 [(10,true,22),(19,true,29),(22,false,42),(30,false,8)]
  .done)
  .done)
  .done))
  (.split 22
  (.split 19
  (.force 10 [(10,true,22),(19,true,29),(22,false,42),(30,false,8)]
  .done)
  .done)
  .done)))
  (.split 22
  (.split 15
  (.split 14
  (.force 26 [(14,true,13),(15,true,488),(22,false,396),(26,false,102)]
  (.force 32 [(14,true,26),(15,true,24),(30,false,16),(32,false,33)]
  .done))
  (.split 10
  (.force 19 [(10,true,22),(19,true,29),(22,false,42),(30,false,8)]
  .done)
  .done))
  (.split 19
  (.force 10 [(10,true,22),(19,true,29),(22,false,42),(30,false,8)]
  .done)
  .done))
  (.split 32
  (.split 15
  (.force 14 [(14,true,26),(15,true,24),(30,false,16),(32,false,33)]
  .done)
  .done)
  .done)))))))
  (.split 2
  (.force 12 [(2,false,100000),(12,true,100001)]
  (.force 15 [(2,false,100000),(15,true,100001)]
  (.split 7
  (.split 4
  (.split 32
  (.force 14 [(4,true,31),(7,false,4),(14,true,19),(32,false,45)]
  (.force 5 [(4,true,462),(5,true,40),(7,false,7),(32,false,490)]
  (.force 21 [(4,true,436),(7,false,10),(21,true,67),(32,false,487)]
  (.split 13
  (.force 23 [(23,false,100000),(13,true,100001)]
  .done)
  .done))))
  (.split 19
  (.force 13 [(2,false,48),(4,true,21),(13,true,17),(19,true,13)]
  (.force 10 [(2,false,47),(4,true,36),(7,false,1),(10,true,7),(19,true,9)]
  (.force 21 [(2,false,48),(4,true,39),(7,false,1),(19,true,11),(21,true,2)]
  .done)))
  (.split 23
  (.force 13 [(23,false,100000),(13,true,100001)]
  (.split 14
  (.force 29 [(7,false,64),(14,true,429),(23,false,432),(29,true,74)]
  .done)
  .done))
  (.split 29
  (.split 5
  (.force 22 [(5,true,208),(7,false,103),(22,false,395),(29,true,294)]
  .done)
  .done)
  .done))))
  (.split 13
  (.force 23 [(23,false,100000),(13,true,100001)]
  (.split 29
  (.split 5
  (.force 32 [(5,true,2),(7,false,1),(13,true,45),(29,true,4),(32,false,49)]
  (.force 22 [(5,true,208),(7,false,103),(22,false,395),(29,true,294)]
  .done))
  (.split 10
  (.force 21 [(2,false,46),(7,false,2),(10,true,33),(21,true,6),(29,true,12)]
  .done)
  .done))
  (.split 27
  (.force 19 [(2,false,48),(13,true,41),(19,true,10),(27,false,1)]
  .done)
  .done)))
  (.split 29
  (.split 14
  (.force 23 [(7,false,64),(14,true,429),(23,false,432),(29,true,74)]
  (.split 5
  (.force 32 [(5,true,3),(7,false,6),(14,true,37),(29,true,11),(32,false,44)]
  .done)
  .done))
  (.split 22
  (.force 5 [(5,true,208),(7,false,103),(22,false,395),(29,true,294)]
  .done)
  .done))
  (.split 27
  (.split 14
  (.force 19 [(2,false,37),(7,false,5),(14,true,35),(19,true,16),(27,false,7)]
  .done)
  .done)
  .done))))
  (.split 13
  (.force 23 [(23,false,100000),(13,true,100001)]
  (.split 29
  (.split 5
  (.force 21 [(2,false,49),(5,true,12),(13,true,22),(29,true,18)]
  (.split 22
  (.force 26 [(5,true,195),(22,false,405),(26,false,92),(29,true,308)]
  .done)
  .done))
  (.split 21
  (.split 19
  (.force 10 [(2,false,49),(10,true,4),(13,true,23),(19,true,13),(21,true,5),(29,true,6)]
  .done)
  .done)
  .done))
  (.split 19
  (.split 4
  (.split 0
  (.force 27 [(0,true,5),(2,false,49),(4,true,24),(13,true,11),(19,true,11)]
  .done)
  .done)
  .done)
  .done)))
  (.split 5
  (.split 29
  (.split 22
  (.force 26 [(5,true,195),(22,false,405),(26,false,92),(29,true,308)]
  (.force 9 [(5,true,20),(9,false,14),(22,false,35),(29,true,30)]
  .done))
  (.split 4
  (.force 21 [(2,false,49),(4,true,21),(5,true,12),(21,true,3),(29,true,16)]
  .done)
  .done))
  (.split 19
  (.split 4
  (.force 0 [(0,true,8),(2,false,49),(4,true,35),(19,true,8)]
  .done)
  .done)
  .done))
  (.split 29
  (.split 21
  (.split 10
  (.split 4
  (.force 0 [(0,true,13),(2,false,49),(10,true,20),(21,true,8),(29,true,11)]
  .done)
  .done)
  .done)
  .done)
  .done))))))
  (.split 32
  (.split 7
  (.split 4
  (.force 14 [(4,true,31),(7,false,4),(14,true,19),(32,false,45)]
  (.force 5 [(4,true,462),(5,true,40),(7,false,7),(32,false,490)]
  (.force 21 [(4,true,436),(7,false,10),(21,true,67),(32,false,487)]
  (.split 13
  (.force 23 [(23,false,100000),(13,true,100001)]
  (.force 27 [(7,false,9),(13,true,504),(27,false,8),(32,false,479)]
  .done))
  (.split 22
  (.force 24 [(4,true,319),(7,false,12),(22,false,67),(24,true,184),(32,false,417)]
  .done)
  .done)))))
  (.split 29
  (.split 14
  (.force 5 [(5,true,3),(7,false,6),(14,true,37),(29,true,11),(32,false,44)]
  (.force 15 [(7,false,48),(14,true,363),(15,true,74),(29,true,68),(32,false,446)]
  (.force 23 [(7,false,64),(14,true,429),(23,false,432),(29,true,74)]
  (.force 10 [(7,false,60),(10,true,81),(14,true,335),(29,true,89),(32,false,435)]
  .done))))
  (.split 13
  (.force 23 [(23,false,100000),(13,true,100001)]
  (.force 5 [(5,true,2),(7,false,1),(13,true,45),(29,true,4),(32,false,49)]
  (.force 27 [(7,false,9),(13,true,504),(27,false,8),(32,false,479)]
  .done)))
  (.split 22
  (.force 5 [(5,true,208),(7,false,103),(22,false,395),(29,true,294)]
  (.split 10
  (.force 21 [(7,false,3),(10,true,217),(21,true,162),(29,true,123),(32,false,496)]
  .done)
  .done))
  (.split 21
  (.force 10 [(7,false,3),(10,true,217),(21,true,162),(29,true,123),(32,false,496)]
  .done)
  .done))))
  (.split 13
  (.force 23 [(23,false,100000),(13,true,100001)]
  (.force 27 [(7,false,9),(13,true,504),(27,false,8),(32,false,479)]
  (.split 22
  (.split 15
  (.split 26
  (.force 5 [(5,true,4),(15,true,498),(22,false,405),(26,false,94)]
  .done)
  .done)
  .done)
  .done)))
  (.split 15
  (.split 14
  (.force 27 [(7,false,46),(14,true,394),(15,true,110),(27,false,55),(32,false,396)]
  (.split 22
  (.force 26 [(14,true,13),(15,true,488),(22,false,396),(26,false,102)]
  .done)
  .done))
  (.split 22
  (.split 26
  (.force 5 [(5,true,4),(15,true,498),(22,false,405),(26,false,94)]
  .done)
  .done)
  .done))
  (.split 27
  (.split 23
  (.split 14
  (.force 10 [(7,false,77),(10,true,5),(14,true,498),(23,false,351),(27,false,70)]
  .done)
  .done)
  .done)
  .done)))))
  (.split 15
  (.split 22
  (.split 14
  (.force 29 [(14,true,23),(15,true,24),(22,false,11),(29,true,4),(32,false,38)]
  (.force 27 [(14,true,250),(15,true,254),(22,false,110),(27,false,31),(32,false,355)]
  (.force 26 [(14,true,13),(15,true,488),(22,false,396),(26,false,102)]
  (.force 4 [(4,true,175),(14,true,156),(15,true,172),(32,false,497)]
  .done))))
  (.split 5
  (.force 26 [(5,true,4),(15,true,498),(22,false,405),(26,false,94)]
  (.force 9 [(5,true,16),(9,false,145),(15,true,485),(22,false,353)]
  (.split 4
  (.force 10 [(4,true,34),(5,true,2),(10,true,7),(15,true,8),(22,false,14),(32,false,36)]
  .done)
  .done)))
  (.split 13
  (.force 23 [(23,false,100000),(13,true,100001)]
  (.force 27 [(13,true,453),(15,true,52),(27,false,9),(32,false,486)]
  .done))
  (.split 10
  (.force 26 [(10,true,13),(15,true,488),(22,false,401),(26,false,97)]
  .done)
  .done))))
  (.split 13
  (.force 23 [(23,false,100000),(13,true,100001)]
  (.force 27 [(13,true,453),(15,true,52),(27,false,9),(32,false,486)]
  (.split 4
  (.force 14 [(4,true,175),(14,true,156),(15,true,172),(32,false,497)]
  .done)
  .done)))
  (.split 14
  (.force 4 [(4,true,175),(14,true,156),(15,true,172),(32,false,497)]
  (.split 29
  (.force 21 [(14,true,17),(15,true,13),(21,true,13),(29,true,8),(32,false,50)]
  .done)
  .done))
  (.split 21
  (.split 5
  (.force 4 [(4,true,405),(5,true,26),(15,true,35),(21,true,36),(32,false,498)]
  .done)
  .done)
  .done))))
  (.split 13
  (.force 23 [(23,false,100000),(13,true,100001)]
  (.split 29
  (.split 5
  (.force 21 [(5,true,24),(13,true,311),(21,true,90),(29,true,79),(32,false,496)]
  (.split 22
  (.force 26 [(5,true,195),(22,false,405),(26,false,92),(29,true,308)]
  .done)
  .done))
  (.split 22
  (.split 21
  (.force 19 [(13,true,33),(19,true,5),(21,true,7),(22,false,6),(29,true,5),(32,false,43)]
  .done)
  .done)
  .done))
  (.split 22
  (.split 19
  (.split 4
  (.force 21 [(4,true,283),(13,true,83),(19,true,123),(21,true,14),(22,false,186),(32,false,311)]
  .done)
  .done)
  .done)
  .done)))
  (.split 5
  (.split 29
  (.split 22
  (.force 26 [(5,true,195),(22,false,405),(26,false,92),(29,true,308)]
  (.force 9 [(5,true,20),(9,false,14),(22,false,35),(29,true,30)]
  .done))
  (.split 21
  (.force 4 [(4,true,330),(5,true,49),(21,true,67),(29,true,55),(32,false,498)]
  .done)
  .done))
  (.split 22
  (.split 19
  (.force 4 [(4,true,362),(5,true,11),(19,true,130),(22,false,222),(32,false,275)]
  .done)
  .done)
  .done))
  (.split 29
  (.split 22
  (.split 21
  (.split 19
  (.force 10 [(10,true,19),(19,true,10),(21,true,10),(22,false,25),(29,true,12),(32,false,25)]
  .done)
  .done)
  .done)
  .done)
  .done)))))
  (.split 23
  (.force 13 [(23,false,100000),(13,true,100001)]
  (.split 22
  (.split 15
  (.split 26
  (.force 5 [(5,true,4),(15,true,498),(22,false,405),(26,false,94)]
  (.force 10 [(10,true,13),(15,true,488),(22,false,401),(26,false,97)]
  (.force 14 [(14,true,13),(15,true,488),(22,false,396),(26,false,102)]
  .done)))
  (.split 29
  (.force 14 [(14,true,24),(15,true,23),(22,false,18),(23,false,32),(29,true,4)]
  (.split 5
  (.force 9 [(5,true,20),(9,false,14),(22,false,35),(29,true,30)]
  .done)
  .done))
  (.split 4
  (.force 24 [(4,true,31),(15,true,5),(22,false,16),(23,false,33),(24,true,14)]
  .done)
  .done)))
  (.split 29
  (.split 5
  (.force 26 [(5,true,195),(22,false,405),(26,false,92),(29,true,308)]
  (.force 9 [(5,true,20),(9,false,14),(22,false,35),(29,true,30)]
  .done))
  (.split 7
  (.force 14 [(7,false,64),(14,true,429),(23,false,432),(29,true,74)]
  .done)
  .done))
  (.split 27
  (.split 14
  (.split 7
  (.force 4 [(4,true,253),(7,false,45),(14,true,252),(22,false,71),(23,false,370),(27,false,10)]
  .done)
  .done)
  .done)
  .done)))
  (.split 14
  (.split 7
  (.force 29 [(7,false,64),(14,true,429),(23,false,432),(29,true,74)]
  (.split 27
  (.force 4 [(4,true,1),(7,false,8),(14,true,50),(23,false,35),(27,false,7)]
  .done)
  .done))
  (.split 29
  (.split 21
  (.force 15 [(14,true,1993),(15,true,1031),(21,true,1269),(23,false,4997),(29,true,709)]
  .done)
  .done)
  .done))
  .done)))
  (.split 22
  (.split 5
  (.split 29
  (.force 26 [(5,true,195),(22,false,405),(26,false,92),(29,true,308)]
  (.force 9 [(5,true,20),(9,false,14),(22,false,35),(29,true,30)]
  (.force 7 [(5,true,208),(7,false,103),(22,false,395),(29,true,294)]
  .done)))
  (.split 15
  (.force 26 [(5,true,4),(15,true,498),(22,false,405),(26,false,94)]
  (.force 9 [(5,true,16),(9,false,145),(15,true,485),(22,false,353)]
  .done))
  .done))
  (.split 15
  (.split 26
  (.force 10 [(10,true,13),(15,true,488),(22,false,401),(26,false,97)]
  (.force 14 [(14,true,13),(15,true,488),(22,false,396),(26,false,102)]
  .done))
  (.split 29
  (.split 9
  (.force 10 [(9,false,259),(10,true,286),(15,true,133),(22,false,240),(29,true,82)]
  .done)
  .done)
  .done))
  (.split 29
  (.split 26
  (.split 10
  (.force 7 [(7,false,17),(10,true,358),(22,false,311),(26,false,170),(29,true,143)]
  .done)
  .done)
  .done)
  .done)))
  (.split 29
  (.split 14
  (.split 9
  (.split 7
  (.force 5 [(5,true,104),(7,false,730),(9,false,4268),(14,true,3965),(29,true,934)]
  (.force 15 [(7,false,689),(9,false,4308),(14,true,3948),(15,true,287),(29,true,767)]
  .done))
  .done)
  .done)
  .done)
  .done))))))))))

theorem v1 : check (panel ⟨true,false,false,false,false⟩) masks t1 [] [] = true := by decide +kernel

def t2 : Tree :=
  (.split 17
  (.force 0 [(0,false,100000),(17,true,100001)]
  (.force 2 [(2,false,100000),(17,true,100001)]
  (.force 3 [(3,false,100000),(17,true,100001)]
  (.force 4 [(4,false,100000),(17,true,100001)]
  (.force 5 [(5,false,100000),(17,true,100001)]
  (.force 8 [(8,false,100000),(17,true,100001)]
  (.force 9 [(9,false,100000),(17,true,100001)]
  (.force 10 [(10,false,100000),(17,true,100001)]
  (.force 11 [(11,false,100000),(17,true,100001)]
  (.force 12 [(12,false,100000),(17,true,100001)]
  (.force 16 [(16,false,100000),(17,true,100001)]
  .done)))))))))))
  (.split 19
  (.force 0 [(0,false,100000),(19,true,100001)]
  (.force 2 [(2,false,100000),(19,true,100001)]
  (.force 3 [(3,false,100000),(19,true,100001)]
  (.force 4 [(4,false,100000),(19,true,100001)]
  (.force 5 [(5,false,100000),(19,true,100001)]
  (.force 8 [(8,false,100000),(19,true,100001)]
  (.force 9 [(9,false,100000),(19,true,100001)]
  (.force 10 [(10,false,100000),(19,true,100001)]
  (.force 11 [(11,false,100000),(19,true,100001)]
  (.force 12 [(12,false,100000),(19,true,100001)]
  .done))))))))))
  (.split 1
  (.force 3 [(3,false,100000),(1,true,100001)]
  (.force 4 [(4,false,100000),(1,true,100001)]
  (.force 5 [(5,false,100000),(1,true,100001)]
  (.force 6 [(6,false,100000),(1,true,100001)]
  (.force 7 [(7,false,100000),(1,true,100001)]
  (.force 10 [(10,false,100000),(1,true,100001)]
  (.force 11 [(11,false,100000),(1,true,100001)]
  (.force 12 [(12,false,100000),(1,true,100001)]
  (.force 13 [(13,false,100000),(1,true,100001)]
  .done)))))))))
  (.split 0
  (.force 2 [(2,false,100000),(0,true,100001)]
  (.force 3 [(3,false,100000),(0,true,100001)]
  (.force 4 [(4,false,100000),(0,true,100001)]
  (.force 5 [(5,false,100000),(0,true,100001)]
  (.force 8 [(8,false,100000),(0,true,100001)]
  (.force 9 [(9,false,100000),(0,true,100001)]
  (.force 10 [(10,false,100000),(0,true,100001)]
  (.force 11 [(11,false,100000),(0,true,100001)]
  .done))))))))
  (.split 14
  (.force 3 [(3,false,100000),(14,true,100001)]
  (.force 4 [(4,false,100000),(14,true,100001)]
  (.force 5 [(5,false,100000),(14,true,100001)]
  (.force 6 [(6,false,100000),(14,true,100001)]
  (.force 7 [(7,false,100000),(14,true,100001)]
  (.force 10 [(10,false,100000),(14,true,100001)]
  (.force 11 [(11,false,100000),(14,true,100001)]
  .done)))))))
  (.split 15
  (.force 3 [(15,false,100000),(3,true,100001)]
  (.force 4 [(15,false,100000),(4,true,100001)]
  (.force 7 [(15,false,100000),(7,true,100001)]
  (.force 10 [(15,false,100000),(10,true,100001)]
  (.force 11 [(15,false,100000),(11,true,100001)]
  (.force 12 [(15,false,100000),(12,true,100001)]
  .done))))))
  (.split 20
  (.force 22 [(22,false,100000),(20,true,100001)]
  (.force 23 [(23,false,100000),(20,true,100001)]
  (.force 25 [(25,false,100000),(20,true,100001)]
  (.force 26 [(26,false,100000),(20,true,100001)]
  (.force 30 [(30,false,100000),(20,true,100001)]
  .done)))))
  (.split 2
  (.force 8 [(8,false,100000),(2,true,100001)]
  (.force 9 [(9,false,100000),(2,true,100001)]
  (.force 16 [(16,false,100000),(2,true,100001)]
  (.force 22 [(22,false,100000),(2,true,100001)]
  .done))))
  (.split 6
  (.force 3 [(6,false,100000),(3,true,100001)]
  (.force 4 [(6,false,100000),(4,true,100001)]
  (.force 7 [(6,false,100000),(7,true,100001)]
  .done)))
  (.split 25
  (.force 4 [(25,false,100000),(4,true,100001)]
  (.force 10 [(25,false,100000),(10,true,100001)]
  .done))
  (.split 18
  (.force 9 [(9,false,100000),(18,true,100001)]
  .done)
  .done)))))))))))

theorem v2 : check (panel ⟨false,true,false,false,false⟩) [] t2 [] [] = true := by decide +kernel

def t3 : Tree :=
  (.split 1
  (.force 0 [(0,false,100000),(1,true,100001)]
  (.force 2 [(2,false,100000),(1,true,100001)]
  (.force 3 [(3,false,100000),(1,true,100001)]
  (.force 4 [(4,false,100000),(1,true,100001)]
  (.force 5 [(5,false,100000),(1,true,100001)]
  (.force 6 [(6,false,100000),(1,true,100001)]
  (.force 7 [(7,false,100000),(1,true,100001)]
  (.force 8 [(8,false,100000),(1,true,100001)]
  (.force 9 [(9,false,100000),(1,true,100001)]
  (.force 10 [(10,false,100000),(1,true,100001)]
  (.force 11 [(11,false,100000),(1,true,100001)]
  .done)))))))))))
  (.split 14
  (.force 0 [(0,false,100000),(14,true,100001)]
  (.force 2 [(2,false,100000),(14,true,100001)]
  (.force 3 [(3,false,100000),(14,true,100001)]
  (.force 4 [(4,false,100000),(14,true,100001)]
  (.force 5 [(5,false,100000),(14,true,100001)]
  (.force 6 [(6,false,100000),(14,true,100001)]
  (.force 7 [(7,false,100000),(14,true,100001)]
  (.force 8 [(8,false,100000),(14,true,100001)]
  (.force 9 [(9,false,100000),(14,true,100001)]
  (.force 10 [(10,false,100000),(14,true,100001)]
  .done))))))))))
  (.split 15
  (.force 0 [(15,false,100000),(0,true,100001)]
  (.force 2 [(15,false,100000),(2,true,100001)]
  (.force 3 [(15,false,100000),(3,true,100001)]
  (.force 4 [(15,false,100000),(4,true,100001)]
  (.force 7 [(15,false,100000),(7,true,100001)]
  (.force 8 [(15,false,100000),(8,true,100001)]
  (.force 9 [(15,false,100000),(9,true,100001)]
  (.force 10 [(15,false,100000),(10,true,100001)]
  (.force 11 [(15,false,100000),(11,true,100001)]
  .done)))))))))
  (.split 20
  (.force 2 [(2,false,100000),(20,true,100001)]
  (.force 8 [(8,false,100000),(20,true,100001)]
  (.force 9 [(9,false,100000),(20,true,100001)]
  (.force 16 [(16,false,100000),(20,true,100001)]
  (.force 18 [(18,false,100000),(20,true,100001)]
  (.force 22 [(22,false,100000),(20,true,100001)]
  (.force 23 [(23,false,100000),(20,true,100001)]
  (.force 25 [(25,false,100000),(20,true,100001)]
  .done))))))))
  (.split 6
  (.force 0 [(6,false,100000),(0,true,100001)]
  (.force 3 [(6,false,100000),(3,true,100001)]
  (.force 4 [(6,false,100000),(4,true,100001)]
  (.force 7 [(6,false,100000),(7,true,100001)]
  (.force 10 [(6,false,100000),(10,true,100001)]
  (.force 12 [(6,false,100000),(12,true,100001)]
  (.force 13 [(6,false,100000),(13,true,100001)]
  .done)))))))
  (.split 25
  (.force 4 [(25,false,100000),(4,true,100001)]
  (.force 10 [(25,false,100000),(10,true,100001)]
  (.force 12 [(25,false,100000),(12,true,100001)]
  (.force 16 [(25,false,100000),(16,true,100001)]
  (.force 24 [(25,false,100000),(24,true,100001)]
  (.force 7 [(25,false,100000),(7,true,100001)]
  .done))))))
  (.split 7
  (.force 2 [(2,false,100000),(7,true,100001)]
  (.force 8 [(8,false,100000),(7,true,100001)]
  (.force 23 [(23,false,100000),(7,true,100001)]
  (.force 30 [(30,false,100000),(7,true,100001)]
  (.force 32 [(32,false,100000),(7,true,100001)]
  .done)))))
  (.split 28
  (.split 21
  (.force 32 [(21,true,51),(28,false,2),(32,false,47)]
  (.force 9 [(9,false,4792),(21,true,5006),(28,false,202)]
  (.force 23 [(21,true,503),(23,false,479),(28,false,18)]
  (.split 26
  (.force 22 [(21,true,51),(22,false,23),(26,false,24),(28,false,3)]
  .done)
  .done))))
  (.split 5
  (.force 30 [(30,false,100000),(5,true,100001)]
  (.force 32 [(5,true,51),(28,false,3),(32,false,46)]
  (.force 9 [(5,true,5004),(9,false,4707),(28,false,288)]
  .done)))
  (.split 2
  (.force 12 [(2,false,100000),(12,true,100001)]
  (.split 10
  (.split 0
  (.force 24 [(0,true,151),(2,false,483),(10,true,184),(24,true,177),(28,false,5)]
  .done)
  .done)
  .done))
  (.split 23
  (.force 13 [(23,false,100000),(13,true,100001)]
  .done)
  .done))))
  (.split 30
  (.force 5 [(30,false,100000),(5,true,100001)]
  (.split 21
  (.split 19
  (.force 26 [(19,true,35),(21,true,469),(26,false,152),(30,false,344)]
  (.force 32 [(19,true,87),(21,true,418),(30,false,264),(32,false,231)]
  .done))
  (.split 10
  (.force 26 [(10,true,84),(21,true,421),(26,false,165),(30,false,330)]
  .done)
  .done))
  (.split 2
  (.force 12 [(2,false,100000),(12,true,100001)]
  .done)
  .done)))
  (.split 2
  (.force 12 [(2,false,100000),(12,true,100001)]
  (.split 23
  (.force 13 [(23,false,100000),(13,true,100001)]
  .done)
  .done))
  (.split 23
  (.force 13 [(23,false,100000),(13,true,100001)]
  .done)
  .done)))))))))))

theorem v3 : check (panel ⟨true,true,false,false,false⟩) [] t3 [] [] = true := by decide +kernel

def t4 : Tree :=
  (.split 19
  (.force 0 [(0,false,100000),(19,true,100001)]
  (.force 1 [(1,false,100000),(19,true,100001)]
  (.force 2 [(2,false,100000),(19,true,100001)]
  (.force 3 [(3,false,100000),(19,true,100001)]
  (.force 4 [(4,false,100000),(19,true,100001)]
  (.force 5 [(5,false,100000),(19,true,100001)]
  (.force 6 [(6,false,100000),(19,true,100001)]
  (.force 7 [(7,false,100000),(19,true,100001)]
  (.force 8 [(8,false,100000),(19,true,100001)]
  (.force 9 [(9,false,100000),(19,true,100001)]
  (.force 10 [(10,false,100000),(19,true,100001)]
  .done)))))))))))
  (.split 17
  (.force 0 [(0,false,100000),(17,true,100001)]
  (.force 2 [(2,false,100000),(17,true,100001)]
  (.force 3 [(3,false,100000),(17,true,100001)]
  (.force 4 [(4,false,100000),(17,true,100001)]
  (.force 5 [(5,false,100000),(17,true,100001)]
  (.force 6 [(6,false,100000),(17,true,100001)]
  (.force 7 [(7,false,100000),(17,true,100001)]
  (.force 8 [(8,false,100000),(17,true,100001)]
  (.force 9 [(9,false,100000),(17,true,100001)]
  (.force 10 [(10,false,100000),(17,true,100001)]
  .done))))))))))
  (.split 0
  (.force 2 [(2,false,100000),(0,true,100001)]
  (.force 3 [(3,false,100000),(0,true,100001)]
  (.force 4 [(4,false,100000),(0,true,100001)]
  (.force 5 [(5,false,100000),(0,true,100001)]
  (.force 6 [(6,false,100000),(0,true,100001)]
  (.force 7 [(7,false,100000),(0,true,100001)]
  (.force 8 [(8,false,100000),(0,true,100001)]
  (.force 9 [(9,false,100000),(0,true,100001)]
  (.force 10 [(10,false,100000),(0,true,100001)]
  .done)))))))))
  (.split 24
  (.force 3 [(3,false,100000),(24,true,100001)]
  (.force 4 [(4,false,100000),(24,true,100001)]
  (.force 5 [(5,false,100000),(24,true,100001)]
  (.force 6 [(6,false,100000),(24,true,100001)]
  (.force 7 [(7,false,100000),(24,true,100001)]
  (.force 10 [(10,false,100000),(24,true,100001)]
  (.force 11 [(11,false,100000),(24,true,100001)]
  (.force 12 [(12,false,100000),(24,true,100001)]
  .done))))))))
  (.split 15
  (.force 3 [(3,false,100000),(15,true,100001)]
  (.force 4 [(4,false,100000),(15,true,100001)]
  (.force 5 [(5,false,100000),(15,true,100001)]
  (.force 6 [(6,false,100000),(15,true,100001)]
  (.force 7 [(7,false,100000),(15,true,100001)]
  (.force 10 [(10,false,100000),(15,true,100001)]
  (.force 11 [(11,false,100000),(15,true,100001)]
  .done)))))))
  (.split 14
  (.force 3 [(3,false,100000),(14,true,100001)]
  (.force 4 [(4,false,100000),(14,true,100001)]
  (.force 5 [(5,false,100000),(14,true,100001)]
  (.force 6 [(6,false,100000),(14,true,100001)]
  (.force 7 [(7,false,100000),(14,true,100001)]
  (.force 10 [(10,false,100000),(14,true,100001)]
  .done))))))
  (.split 11
  (.force 3 [(3,false,100000),(11,true,100001)]
  (.force 4 [(4,false,100000),(11,true,100001)]
  (.force 6 [(6,false,100000),(11,true,100001)]
  (.force 7 [(7,false,100000),(11,true,100001)]
  (.force 10 [(10,false,100000),(11,true,100001)]
  .done)))))
  (.split 12
  (.force 1 [(12,false,100000),(1,true,100001)]
  (.force 3 [(12,false,100000),(3,true,100001)]
  (.force 4 [(12,false,100000),(4,true,100001)]
  (.force 6 [(12,false,100000),(6,true,100001)]
  .done))))
  (.split 25
  (.force 6 [(6,false,100000),(25,true,100001)]
  (.force 7 [(7,false,100000),(25,true,100001)]
  (.force 22 [(22,false,100000),(25,true,100001)]
  .done)))
  (.split 20
  (.force 7 [(7,false,100000),(20,true,100001)]
  (.force 22 [(22,false,100000),(20,true,100001)]
  .done))
  (.split 2
  (.force 7 [(7,false,100000),(2,true,100001)]
  .done)
  .done)))))))))))

theorem v4 : check (panel ⟨false,false,true,false,false⟩) [] t4 [] [] = true := by decide +kernel

def t5 : Tree :=
  (.split 19
  (.force 0 [(0,false,100000),(19,true,100001)]
  (.force 2 [(2,false,100000),(19,true,100001)]
  (.force 3 [(3,false,100000),(19,true,100001)]
  (.force 4 [(4,false,100000),(19,true,100001)]
  (.force 5 [(5,false,100000),(19,true,100001)]
  (.force 6 [(6,false,100000),(19,true,100001)]
  (.force 7 [(7,false,100000),(19,true,100001)]
  (.force 8 [(8,false,100000),(19,true,100001)]
  (.force 9 [(9,false,100000),(19,true,100001)]
  (.force 10 [(10,false,100000),(19,true,100001)]
  (.force 11 [(11,false,100000),(19,true,100001)]
  .done)))))))))))
  (.split 24
  (.force 0 [(0,false,100000),(24,true,100001)]
  (.force 2 [(2,false,100000),(24,true,100001)]
  (.force 3 [(3,false,100000),(24,true,100001)]
  (.force 4 [(4,false,100000),(24,true,100001)]
  (.force 5 [(5,false,100000),(24,true,100001)]
  (.force 6 [(6,false,100000),(24,true,100001)]
  (.force 7 [(7,false,100000),(24,true,100001)]
  (.force 8 [(8,false,100000),(24,true,100001)]
  (.force 9 [(9,false,100000),(24,true,100001)]
  (.force 10 [(10,false,100000),(24,true,100001)]
  .done))))))))))
  (.split 15
  (.force 0 [(0,false,100000),(15,true,100001)]
  (.force 2 [(2,false,100000),(15,true,100001)]
  (.force 3 [(3,false,100000),(15,true,100001)]
  (.force 4 [(4,false,100000),(15,true,100001)]
  (.force 5 [(5,false,100000),(15,true,100001)]
  (.force 6 [(6,false,100000),(15,true,100001)]
  (.force 7 [(7,false,100000),(15,true,100001)]
  (.force 8 [(8,false,100000),(15,true,100001)]
  (.force 9 [(9,false,100000),(15,true,100001)]
  .done)))))))))
  (.split 14
  (.force 0 [(0,false,100000),(14,true,100001)]
  (.force 2 [(2,false,100000),(14,true,100001)]
  (.force 3 [(3,false,100000),(14,true,100001)]
  (.force 4 [(4,false,100000),(14,true,100001)]
  (.force 5 [(5,false,100000),(14,true,100001)]
  (.force 6 [(6,false,100000),(14,true,100001)]
  (.force 7 [(7,false,100000),(14,true,100001)]
  (.force 8 [(8,false,100000),(14,true,100001)]
  .done))))))))
  (.split 11
  (.force 0 [(0,false,100000),(11,true,100001)]
  (.force 2 [(2,false,100000),(11,true,100001)]
  (.force 3 [(3,false,100000),(11,true,100001)]
  (.force 4 [(4,false,100000),(11,true,100001)]
  (.force 6 [(6,false,100000),(11,true,100001)]
  (.force 7 [(7,false,100000),(11,true,100001)]
  (.force 8 [(8,false,100000),(11,true,100001)]
  .done)))))))
  (.split 12
  (.force 0 [(12,false,100000),(0,true,100001)]
  (.force 1 [(12,false,100000),(1,true,100001)]
  (.force 2 [(12,false,100000),(2,true,100001)]
  (.force 3 [(12,false,100000),(3,true,100001)]
  (.force 4 [(12,false,100000),(4,true,100001)]
  (.force 6 [(12,false,100000),(6,true,100001)]
  .done))))))
  (.split 25
  (.force 2 [(2,false,100000),(25,true,100001)]
  (.force 6 [(6,false,100000),(25,true,100001)]
  (.force 7 [(7,false,100000),(25,true,100001)]
  (.force 8 [(8,false,100000),(25,true,100001)]
  (.force 9 [(9,false,100000),(25,true,100001)]
  .done)))))
  (.split 20
  (.force 2 [(2,false,100000),(20,true,100001)]
  (.force 7 [(7,false,100000),(20,true,100001)]
  (.force 8 [(8,false,100000),(20,true,100001)]
  (.force 9 [(9,false,100000),(20,true,100001)]
  .done))))
  (.split 1
  (.force 2 [(2,false,100000),(1,true,100001)]
  (.force 7 [(7,false,100000),(1,true,100001)]
  (.force 8 [(8,false,100000),(1,true,100001)]
  .done)))
  (.split 28
  (.split 21
  (.force 32 [(21,true,51),(28,false,2),(32,false,47)]
  (.force 9 [(9,false,4792),(21,true,5006),(28,false,202)]
  .done))
  (.split 5
  (.force 30 [(30,false,100000),(5,true,100001)]
  .done)
  .done))
  (.split 5
  (.force 30 [(30,false,100000),(5,true,100001)]
  .done)
  .done)))))))))))

theorem v5 : check (panel ⟨true,false,true,false,false⟩) [] t5 [] [] = true := by decide +kernel

def t6 : Tree :=
  (.split 19
  (.force 0 [(0,false,100000),(19,true,100001)]
  (.force 2 [(2,false,100000),(19,true,100001)]
  (.force 3 [(3,false,100000),(19,true,100001)]
  (.force 4 [(4,false,100000),(19,true,100001)]
  (.force 5 [(5,false,100000),(19,true,100001)]
  (.force 8 [(8,false,100000),(19,true,100001)]
  (.force 9 [(9,false,100000),(19,true,100001)]
  (.force 10 [(10,false,100000),(19,true,100001)]
  (.force 11 [(11,false,100000),(19,true,100001)]
  (.force 12 [(12,false,100000),(19,true,100001)]
  (.force 16 [(16,false,100000),(19,true,100001)]
  .done)))))))))))
  (.split 24
  (.force 3 [(3,false,100000),(24,true,100001)]
  (.force 4 [(4,false,100000),(24,true,100001)]
  (.force 5 [(5,false,100000),(24,true,100001)]
  (.force 10 [(10,false,100000),(24,true,100001)]
  (.force 11 [(11,false,100000),(24,true,100001)]
  (.force 12 [(12,false,100000),(24,true,100001)]
  (.force 20 [(20,false,100000),(24,true,100001)]
  (.force 21 [(21,false,100000),(24,true,100001)]
  (.force 22 [(22,false,100000),(24,true,100001)]
  (.force 23 [(23,false,100000),(24,true,100001)]
  .done))))))))))
  (.split 1
  (.force 3 [(3,false,100000),(1,true,100001)]
  (.force 4 [(4,false,100000),(1,true,100001)]
  (.force 5 [(5,false,100000),(1,true,100001)]
  (.force 6 [(6,false,100000),(1,true,100001)]
  (.force 7 [(7,false,100000),(1,true,100001)]
  (.force 10 [(10,false,100000),(1,true,100001)]
  (.force 13 [(13,false,100000),(1,true,100001)]
  (.force 20 [(20,false,100000),(1,true,100001)]
  (.force 21 [(21,false,100000),(1,true,100001)]
  .done)))))))))
  (.split 17
  (.force 0 [(0,false,100000),(17,true,100001)]
  (.force 2 [(2,false,100000),(17,true,100001)]
  (.force 3 [(3,false,100000),(17,true,100001)]
  (.force 4 [(4,false,100000),(17,true,100001)]
  (.force 5 [(5,false,100000),(17,true,100001)]
  (.force 8 [(8,false,100000),(17,true,100001)]
  (.force 9 [(9,false,100000),(17,true,100001)]
  (.force 10 [(10,false,100000),(17,true,100001)]
  .done))))))))
  (.split 14
  (.force 3 [(3,false,100000),(14,true,100001)]
  (.force 4 [(4,false,100000),(14,true,100001)]
  (.force 5 [(5,false,100000),(14,true,100001)]
  (.force 6 [(6,false,100000),(14,true,100001)]
  (.force 7 [(7,false,100000),(14,true,100001)]
  (.force 10 [(10,false,100000),(14,true,100001)]
  (.force 11 [(11,false,100000),(14,true,100001)]
  .done)))))))
  (.split 0
  (.force 2 [(2,false,100000),(0,true,100001)]
  (.force 3 [(3,false,100000),(0,true,100001)]
  (.force 4 [(4,false,100000),(0,true,100001)]
  (.force 5 [(5,false,100000),(0,true,100001)]
  (.force 8 [(8,false,100000),(0,true,100001)]
  (.force 9 [(9,false,100000),(0,true,100001)]
  .done))))))
  (.split 15
  (.force 3 [(3,false,100000),(15,true,100001)]
  (.force 4 [(4,false,100000),(15,true,100001)]
  (.force 6 [(6,false,100000),(15,true,100001)]
  (.force 7 [(7,false,100000),(15,true,100001)]
  (.force 10 [(10,false,100000),(15,true,100001)]
  .done)))))
  (.split 11
  (.force 3 [(3,false,100000),(11,true,100001)]
  (.force 4 [(4,false,100000),(11,true,100001)]
  (.force 10 [(10,false,100000),(11,true,100001)]
  (.force 12 [(12,false,100000),(11,true,100001)]
  .done))))
  (.split 12
  (.force 3 [(12,false,100000),(3,true,100001)]
  (.force 4 [(12,false,100000),(4,true,100001)]
  (.force 10 [(12,false,100000),(10,true,100001)]
  .done)))
  (.split 25
  (.force 22 [(22,false,100000),(25,true,100001)]
  (.force 23 [(23,false,100000),(25,true,100001)]
  .done))
  (.split 20
  (.force 22 [(22,false,100000),(20,true,100001)]
  .done)
  .done)))))))))))

theorem v6 : check (panel ⟨false,true,true,false,false⟩) [] t6 [] [] = true := by decide +kernel

def t7 : Tree :=
  (.split 24
  (.force 0 [(0,false,100000),(24,true,100001)]
  (.force 2 [(2,false,100000),(24,true,100001)]
  (.force 3 [(3,false,100000),(24,true,100001)]
  (.force 4 [(4,false,100000),(24,true,100001)]
  (.force 5 [(5,false,100000),(24,true,100001)]
  (.force 8 [(8,false,100000),(24,true,100001)]
  (.force 9 [(9,false,100000),(24,true,100001)]
  (.force 10 [(10,false,100000),(24,true,100001)]
  (.force 11 [(11,false,100000),(24,true,100001)]
  (.force 12 [(12,false,100000),(24,true,100001)]
  (.force 16 [(16,false,100000),(24,true,100001)]
  .done)))))))))))
  (.split 14
  (.force 0 [(0,false,100000),(14,true,100001)]
  (.force 2 [(2,false,100000),(14,true,100001)]
  (.force 3 [(3,false,100000),(14,true,100001)]
  (.force 4 [(4,false,100000),(14,true,100001)]
  (.force 5 [(5,false,100000),(14,true,100001)]
  (.force 6 [(6,false,100000),(14,true,100001)]
  (.force 7 [(7,false,100000),(14,true,100001)]
  (.force 8 [(8,false,100000),(14,true,100001)]
  (.force 9 [(9,false,100000),(14,true,100001)]
  (.force 10 [(10,false,100000),(14,true,100001)]
  .done))))))))))
  (.split 19
  (.force 0 [(0,false,100000),(19,true,100001)]
  (.force 2 [(2,false,100000),(19,true,100001)]
  (.force 3 [(3,false,100000),(19,true,100001)]
  (.force 4 [(4,false,100000),(19,true,100001)]
  (.force 5 [(5,false,100000),(19,true,100001)]
  (.force 8 [(8,false,100000),(19,true,100001)]
  (.force 9 [(9,false,100000),(19,true,100001)]
  (.force 10 [(10,false,100000),(19,true,100001)]
  (.force 11 [(11,false,100000),(19,true,100001)]
  .done)))))))))
  (.split 1
  (.force 0 [(0,false,100000),(1,true,100001)]
  (.force 2 [(2,false,100000),(1,true,100001)]
  (.force 3 [(3,false,100000),(1,true,100001)]
  (.force 4 [(4,false,100000),(1,true,100001)]
  (.force 5 [(5,false,100000),(1,true,100001)]
  (.force 6 [(6,false,100000),(1,true,100001)]
  (.force 7 [(7,false,100000),(1,true,100001)]
  (.force 8 [(8,false,100000),(1,true,100001)]
  .done))))))))
  (.split 15
  (.force 0 [(0,false,100000),(15,true,100001)]
  (.force 2 [(2,false,100000),(15,true,100001)]
  (.force 3 [(3,false,100000),(15,true,100001)]
  (.force 4 [(4,false,100000),(15,true,100001)]
  (.force 6 [(6,false,100000),(15,true,100001)]
  (.force 7 [(7,false,100000),(15,true,100001)]
  (.force 8 [(8,false,100000),(15,true,100001)]
  .done)))))))
  (.split 11
  (.force 0 [(0,false,100000),(11,true,100001)]
  (.force 2 [(2,false,100000),(11,true,100001)]
  (.force 3 [(3,false,100000),(11,true,100001)]
  (.force 4 [(4,false,100000),(11,true,100001)]
  (.force 8 [(8,false,100000),(11,true,100001)]
  (.force 9 [(9,false,100000),(11,true,100001)]
  .done))))))
  (.split 12
  (.force 0 [(12,false,100000),(0,true,100001)]
  (.force 2 [(12,false,100000),(2,true,100001)]
  (.force 3 [(12,false,100000),(3,true,100001)]
  (.force 4 [(12,false,100000),(4,true,100001)]
  (.force 8 [(12,false,100000),(8,true,100001)]
  .done)))))
  (.split 25
  (.force 2 [(2,false,100000),(25,true,100001)]
  (.force 8 [(8,false,100000),(25,true,100001)]
  (.force 9 [(9,false,100000),(25,true,100001)]
  (.force 17 [(17,false,100000),(25,true,100001)]
  .done))))
  (.split 20
  (.force 2 [(2,false,100000),(20,true,100001)]
  (.force 8 [(8,false,100000),(20,true,100001)]
  (.force 9 [(9,false,100000),(20,true,100001)]
  .done)))
  (.split 6
  (.force 0 [(6,false,100000),(0,true,100001)]
  (.force 3 [(6,false,100000),(3,true,100001)]
  .done))
  (.split 7
  (.force 2 [(2,false,100000),(7,true,100001)]
  .done)
  .done)))))))))))

theorem v7 : check (panel ⟨true,true,true,false,false⟩) [] t7 [] [] = true := by decide +kernel

def t8 : Tree :=
  (.split 19
  (.force 0 [(0,false,100000),(19,true,100001)]
  (.force 2 [(2,false,100000),(19,true,100001)]
  (.force 3 [(3,false,100000),(19,true,100001)]
  (.force 4 [(4,false,100000),(19,true,100001)]
  (.force 5 [(5,false,100000),(19,true,100001)]
  (.force 6 [(6,false,100000),(19,true,100001)]
  (.force 7 [(7,false,100000),(19,true,100001)]
  (.force 8 [(8,false,100000),(19,true,100001)]
  (.force 9 [(9,false,100000),(19,true,100001)]
  (.force 10 [(10,false,100000),(19,true,100001)]
  (.force 11 [(11,false,100000),(19,true,100001)]
  .done)))))))))))
  (.split 29
  (.force 3 [(3,false,100000),(29,true,100001)]
  (.force 4 [(4,false,100000),(29,true,100001)]
  (.force 5 [(5,false,100000),(29,true,100001)]
  (.force 6 [(6,false,100000),(29,true,100001)]
  (.force 7 [(7,false,100000),(29,true,100001)]
  (.force 10 [(10,false,100000),(29,true,100001)]
  (.force 11 [(11,false,100000),(29,true,100001)]
  (.force 12 [(12,false,100000),(29,true,100001)]
  (.force 13 [(13,false,100000),(29,true,100001)]
  (.force 14 [(14,false,100000),(29,true,100001)]
  .done))))))))))
  (.split 17
  (.force 0 [(0,false,100000),(17,true,100001)]
  (.force 2 [(2,false,100000),(17,true,100001)]
  (.force 3 [(3,false,100000),(17,true,100001)]
  (.force 4 [(4,false,100000),(17,true,100001)]
  (.force 5 [(5,false,100000),(17,true,100001)]
  (.force 6 [(6,false,100000),(17,true,100001)]
  (.force 7 [(7,false,100000),(17,true,100001)]
  (.force 8 [(8,false,100000),(17,true,100001)]
  (.force 9 [(9,false,100000),(17,true,100001)]
  .done)))))))))
  (.split 27
  (.force 1 [(27,false,100000),(1,true,100001)]
  (.force 3 [(27,false,100000),(3,true,100001)]
  (.force 4 [(27,false,100000),(4,true,100001)]
  (.force 6 [(27,false,100000),(6,true,100001)]
  (.force 10 [(27,false,100000),(10,true,100001)]
  (.force 11 [(27,false,100000),(11,true,100001)]
  (.force 12 [(27,false,100000),(12,true,100001)]
  (.force 13 [(27,false,100000),(13,true,100001)]
  .done))))))))
  (.split 0
  (.force 2 [(2,false,100000),(0,true,100001)]
  (.force 3 [(3,false,100000),(0,true,100001)]
  (.force 4 [(4,false,100000),(0,true,100001)]
  (.force 5 [(5,false,100000),(0,true,100001)]
  (.force 6 [(6,false,100000),(0,true,100001)]
  (.force 7 [(7,false,100000),(0,true,100001)]
  (.force 8 [(8,false,100000),(0,true,100001)]
  .done)))))))
  (.split 30
  (.force 1 [(30,false,100000),(1,true,100001)]
  (.force 5 [(30,false,100000),(5,true,100001)]
  (.force 15 [(30,false,100000),(15,true,100001)]
  (.force 20 [(30,false,100000),(20,true,100001)]
  (.force 21 [(30,false,100000),(21,true,100001)]
  (.force 24 [(30,false,100000),(24,true,100001)]
  .done))))))
  (.split 20
  (.force 7 [(7,false,100000),(20,true,100001)]
  (.force 22 [(22,false,100000),(20,true,100001)]
  (.force 23 [(23,false,100000),(20,true,100001)]
  (.force 31 [(31,false,100000),(20,true,100001)]
  (.force 32 [(32,false,100000),(20,true,100001)]
  .done)))))
  (.split 2
  (.force 7 [(7,false,100000),(2,true,100001)]
  (.force 8 [(8,false,100000),(2,true,100001)]
  (.force 9 [(9,false,100000),(2,true,100001)]
  (.force 16 [(16,false,100000),(2,true,100001)]
  .done))))
  (.split 1
  (.force 7 [(7,false,100000),(1,true,100001)]
  (.force 22 [(22,false,100000),(1,true,100001)]
  (.force 23 [(23,false,100000),(1,true,100001)]
  .done)))
  (.split 26
  (.force 7 [(7,false,100000),(26,true,100001)]
  (.force 21 [(21,false,100000),(26,true,100001)]
  .done))
  (.split 18
  (.force 9 [(9,false,100000),(18,true,100001)]
  .done)
  .done)))))))))))

theorem v8 : check (panel ⟨false,false,false,true,false⟩) [] t8 [] [] = true := by decide +kernel

def t9 : Tree :=
  (.split 29
  (.force 0 [(0,false,100000),(29,true,100001)]
  (.force 2 [(2,false,100000),(29,true,100001)]
  (.force 3 [(3,false,100000),(29,true,100001)]
  (.force 4 [(4,false,100000),(29,true,100001)]
  (.force 5 [(5,false,100000),(29,true,100001)]
  (.force 6 [(6,false,100000),(29,true,100001)]
  (.force 7 [(7,false,100000),(29,true,100001)]
  (.force 8 [(8,false,100000),(29,true,100001)]
  (.force 9 [(9,false,100000),(29,true,100001)]
  (.force 10 [(10,false,100000),(29,true,100001)]
  (.force 11 [(11,false,100000),(29,true,100001)]
  .done)))))))))))
  (.split 27
  (.force 0 [(27,false,100000),(0,true,100001)]
  (.force 1 [(27,false,100000),(1,true,100001)]
  (.force 2 [(27,false,100000),(2,true,100001)]
  (.force 3 [(27,false,100000),(3,true,100001)]
  (.force 4 [(27,false,100000),(4,true,100001)]
  (.force 6 [(27,false,100000),(6,true,100001)]
  (.force 8 [(27,false,100000),(8,true,100001)]
  (.force 9 [(27,false,100000),(9,true,100001)]
  (.force 10 [(27,false,100000),(10,true,100001)]
  (.force 11 [(27,false,100000),(11,true,100001)]
  .done))))))))))
  (.split 20
  (.force 2 [(2,false,100000),(20,true,100001)]
  (.force 7 [(7,false,100000),(20,true,100001)]
  (.force 8 [(8,false,100000),(20,true,100001)]
  (.force 9 [(9,false,100000),(20,true,100001)]
  (.force 16 [(16,false,100000),(20,true,100001)]
  (.force 18 [(18,false,100000),(20,true,100001)]
  (.force 22 [(22,false,100000),(20,true,100001)]
  (.force 23 [(23,false,100000),(20,true,100001)]
  (.force 31 [(31,false,100000),(20,true,100001)]
  .done)))))))))
  (.split 1
  (.force 2 [(2,false,100000),(1,true,100001)]
  (.force 7 [(7,false,100000),(1,true,100001)]
  (.force 8 [(8,false,100000),(1,true,100001)]
  (.force 9 [(9,false,100000),(1,true,100001)]
  (.force 19 [(19,false,100000),(1,true,100001)]
  (.force 22 [(22,false,100000),(1,true,100001)]
  (.force 23 [(23,false,100000),(1,true,100001)]
  (.force 32 [(32,false,100000),(1,true,100001)]
  .done))))))))
  (.split 30
  (.force 0 [(30,false,100000),(0,true,100001)]
  (.force 5 [(30,false,100000),(5,true,100001)]
  (.force 15 [(30,false,100000),(15,true,100001)]
  (.force 19 [(30,false,100000),(19,true,100001)]
  (.force 21 [(30,false,100000),(21,true,100001)]
  (.force 24 [(30,false,100000),(24,true,100001)]
  (.force 26 [(30,false,100000),(26,true,100001)]
  .done)))))))
  (.split 26
  (.force 2 [(2,false,100000),(26,true,100001)]
  (.force 7 [(7,false,100000),(26,true,100001)]
  (.force 21 [(21,false,100000),(26,true,100001)]
  (.force 23 [(23,false,100000),(26,true,100001)]
  (.force 25 [(25,false,100000),(26,true,100001)]
  (.force 32 [(32,false,100000),(26,true,100001)]
  .done))))))
  (.split 25
  (.force 12 [(25,false,100000),(12,true,100001)]
  (.force 13 [(25,false,100000),(13,true,100001)]
  (.force 24 [(25,false,100000),(24,true,100001)]
  (.split 15
  (.force 2 [(2,false,100000),(15,true,100001)]
  (.split 4
  (.split 32
  (.force 14 [(4,true,175),(14,true,156),(15,true,172),(32,false,497)]
  .done)
  .done)
  .done))
  (.split 4
  (.split 7
  (.split 32
  (.force 14 [(4,true,31),(7,false,4),(14,true,19),(32,false,45)]
  .done)
  .done)
  .done)
  .done)))))
  (.split 2
  (.force 12 [(2,false,100000),(12,true,100001)]
  (.force 15 [(2,false,100000),(15,true,100001)]
  (.split 13
  (.force 23 [(23,false,100000),(13,true,100001)]
  (.split 4
  (.split 7
  (.force 19 [(2,false,48),(4,true,21),(13,true,17),(19,true,13)]
  .done)
  .done)
  .done))
  (.split 4
  (.split 7
  (.split 32
  (.force 14 [(4,true,31),(7,false,4),(14,true,19),(32,false,45)]
  .done)
  .done)
  .done)
  .done))))
  (.split 23
  (.force 13 [(23,false,100000),(13,true,100001)]
  (.split 4
  (.split 32
  (.split 7
  (.force 14 [(4,true,31),(7,false,4),(14,true,19),(32,false,45)]
  (.force 5 [(4,true,462),(5,true,40),(7,false,7),(32,false,490)]
  .done))
  (.split 15
  (.force 14 [(4,true,175),(14,true,156),(15,true,172),(32,false,497)]
  .done)
  .done))
  (.split 22
  (.split 15
  (.force 24 [(4,true,31),(15,true,5),(22,false,16),(23,false,33),(24,true,14)]
  .done)
  .done)
  .done))
  (.split 22
  (.split 15
  (.split 9
  (.force 5 [(5,true,16),(9,false,145),(15,true,485),(22,false,353)]
  .done)
  .done)
  .done)
  .done)))
  (.split 32
  (.split 4
  (.split 7
  (.force 14 [(4,true,31),(7,false,4),(14,true,19),(32,false,45)]
  (.force 5 [(4,true,462),(5,true,40),(7,false,7),(32,false,490)]
  .done))
  (.split 15
  (.force 14 [(4,true,175),(14,true,156),(15,true,172),(32,false,497)]
  .done)
  .done))
  (.split 22
  (.split 15
  (.split 9
  (.force 5 [(5,true,16),(9,false,145),(15,true,485),(22,false,353)]
  .done)
  .done)
  .done)
  .done))
  (.split 22
  (.split 15
  (.split 9
  (.force 5 [(5,true,16),(9,false,145),(15,true,485),(22,false,353)]
  .done)
  .done)
  .done)
  .done)))))))))))

theorem v9 : check (panel ⟨true,false,false,true,false⟩) [] t9 [] [] = true := by decide +kernel

def t10 : Tree :=
  (.split 17
  (.force 0 [(0,false,100000),(17,true,100001)]
  (.force 2 [(2,false,100000),(17,true,100001)]
  (.force 3 [(3,false,100000),(17,true,100001)]
  (.force 4 [(4,false,100000),(17,true,100001)]
  (.force 5 [(5,false,100000),(17,true,100001)]
  (.force 8 [(8,false,100000),(17,true,100001)]
  (.force 9 [(9,false,100000),(17,true,100001)]
  (.force 10 [(10,false,100000),(17,true,100001)]
  (.force 11 [(11,false,100000),(17,true,100001)]
  (.force 12 [(12,false,100000),(17,true,100001)]
  (.force 16 [(16,false,100000),(17,true,100001)]
  .done)))))))))))
  (.split 1
  (.force 3 [(3,false,100000),(1,true,100001)]
  (.force 4 [(4,false,100000),(1,true,100001)]
  (.force 5 [(5,false,100000),(1,true,100001)]
  (.force 6 [(6,false,100000),(1,true,100001)]
  (.force 7 [(7,false,100000),(1,true,100001)]
  (.force 10 [(10,false,100000),(1,true,100001)]
  (.force 11 [(11,false,100000),(1,true,100001)]
  (.force 12 [(12,false,100000),(1,true,100001)]
  (.force 13 [(13,false,100000),(1,true,100001)]
  (.force 14 [(14,false,100000),(1,true,100001)]
  .done))))))))))
  (.split 19
  (.force 0 [(0,false,100000),(19,true,100001)]
  (.force 2 [(2,false,100000),(19,true,100001)]
  (.force 3 [(3,false,100000),(19,true,100001)]
  (.force 4 [(4,false,100000),(19,true,100001)]
  (.force 5 [(5,false,100000),(19,true,100001)]
  (.force 8 [(8,false,100000),(19,true,100001)]
  (.force 9 [(9,false,100000),(19,true,100001)]
  (.force 10 [(10,false,100000),(19,true,100001)]
  (.force 11 [(11,false,100000),(19,true,100001)]
  .done)))))))))
  (.split 29
  (.force 3 [(3,false,100000),(29,true,100001)]
  (.force 4 [(4,false,100000),(29,true,100001)]
  (.force 5 [(5,false,100000),(29,true,100001)]
  (.force 10 [(10,false,100000),(29,true,100001)]
  (.force 11 [(11,false,100000),(29,true,100001)]
  (.force 12 [(12,false,100000),(29,true,100001)]
  (.force 20 [(20,false,100000),(29,true,100001)]
  (.force 21 [(21,false,100000),(29,true,100001)]
  .done))))))))
  (.split 14
  (.force 3 [(3,false,100000),(14,true,100001)]
  (.force 4 [(4,false,100000),(14,true,100001)]
  (.force 5 [(5,false,100000),(14,true,100001)]
  (.force 6 [(6,false,100000),(14,true,100001)]
  (.force 7 [(7,false,100000),(14,true,100001)]
  (.force 10 [(10,false,100000),(14,true,100001)]
  (.force 11 [(11,false,100000),(14,true,100001)]
  .done)))))))
  (.split 0
  (.force 2 [(2,false,100000),(0,true,100001)]
  (.force 3 [(3,false,100000),(0,true,100001)]
  (.force 4 [(4,false,100000),(0,true,100001)]
  (.force 5 [(5,false,100000),(0,true,100001)]
  (.force 8 [(8,false,100000),(0,true,100001)]
  (.force 9 [(9,false,100000),(0,true,100001)]
  .done))))))
  (.split 27
  (.force 3 [(27,false,100000),(3,true,100001)]
  (.force 4 [(27,false,100000),(4,true,100001)]
  (.force 10 [(27,false,100000),(10,true,100001)]
  (.force 11 [(27,false,100000),(11,true,100001)]
  (.force 12 [(27,false,100000),(12,true,100001)]
  .done)))))
  (.split 15
  (.force 3 [(15,false,100000),(3,true,100001)]
  (.force 4 [(15,false,100000),(4,true,100001)]
  (.force 7 [(15,false,100000),(7,true,100001)]
  (.force 10 [(15,false,100000),(10,true,100001)]
  .done))))
  (.split 6
  (.force 3 [(6,false,100000),(3,true,100001)]
  (.force 4 [(6,false,100000),(4,true,100001)]
  (.force 7 [(6,false,100000),(7,true,100001)]
  .done)))
  (.split 30
  (.force 5 [(30,false,100000),(5,true,100001)]
  (.force 20 [(30,false,100000),(20,true,100001)]
  .done))
  (.split 25
  (.force 12 [(25,false,100000),(12,true,100001)]
  .done)
  .done)))))))))))

theorem v10 : check (panel ⟨false,true,false,true,false⟩) [] t10 [] [] = true := by decide +kernel

def t11 : Tree :=
  (.split 1
  (.force 0 [(0,false,100000),(1,true,100001)]
  (.force 2 [(2,false,100000),(1,true,100001)]
  (.force 3 [(3,false,100000),(1,true,100001)]
  (.force 4 [(4,false,100000),(1,true,100001)]
  (.force 5 [(5,false,100000),(1,true,100001)]
  (.force 6 [(6,false,100000),(1,true,100001)]
  (.force 7 [(7,false,100000),(1,true,100001)]
  (.force 8 [(8,false,100000),(1,true,100001)]
  (.force 9 [(9,false,100000),(1,true,100001)]
  (.force 10 [(10,false,100000),(1,true,100001)]
  (.force 11 [(11,false,100000),(1,true,100001)]
  .done)))))))))))
  (.split 29
  (.force 0 [(0,false,100000),(29,true,100001)]
  (.force 2 [(2,false,100000),(29,true,100001)]
  (.force 3 [(3,false,100000),(29,true,100001)]
  (.force 4 [(4,false,100000),(29,true,100001)]
  (.force 5 [(5,false,100000),(29,true,100001)]
  (.force 8 [(8,false,100000),(29,true,100001)]
  (.force 9 [(9,false,100000),(29,true,100001)]
  (.force 10 [(10,false,100000),(29,true,100001)]
  (.force 11 [(11,false,100000),(29,true,100001)]
  (.force 12 [(12,false,100000),(29,true,100001)]
  .done))))))))))
  (.split 14
  (.force 0 [(0,false,100000),(14,true,100001)]
  (.force 2 [(2,false,100000),(14,true,100001)]
  (.force 3 [(3,false,100000),(14,true,100001)]
  (.force 4 [(4,false,100000),(14,true,100001)]
  (.force 5 [(5,false,100000),(14,true,100001)]
  (.force 6 [(6,false,100000),(14,true,100001)]
  (.force 7 [(7,false,100000),(14,true,100001)]
  (.force 8 [(8,false,100000),(14,true,100001)]
  (.force 9 [(9,false,100000),(14,true,100001)]
  .done)))))))))
  (.split 27
  (.force 0 [(27,false,100000),(0,true,100001)]
  (.force 2 [(27,false,100000),(2,true,100001)]
  (.force 3 [(27,false,100000),(3,true,100001)]
  (.force 4 [(27,false,100000),(4,true,100001)]
  (.force 8 [(27,false,100000),(8,true,100001)]
  (.force 9 [(27,false,100000),(9,true,100001)]
  (.force 10 [(27,false,100000),(10,true,100001)]
  (.force 11 [(27,false,100000),(11,true,100001)]
  .done))))))))
  (.split 15
  (.force 0 [(15,false,100000),(0,true,100001)]
  (.force 2 [(15,false,100000),(2,true,100001)]
  (.force 3 [(15,false,100000),(3,true,100001)]
  (.force 4 [(15,false,100000),(4,true,100001)]
  (.force 7 [(15,false,100000),(7,true,100001)]
  (.force 8 [(15,false,100000),(8,true,100001)]
  (.force 9 [(15,false,100000),(9,true,100001)]
  .done)))))))
  (.split 6
  (.force 0 [(6,false,100000),(0,true,100001)]
  (.force 3 [(6,false,100000),(3,true,100001)]
  (.force 4 [(6,false,100000),(4,true,100001)]
  (.force 7 [(6,false,100000),(7,true,100001)]
  (.force 10 [(6,false,100000),(10,true,100001)]
  (.force 12 [(6,false,100000),(12,true,100001)]
  .done))))))
  (.split 20
  (.force 2 [(2,false,100000),(20,true,100001)]
  (.force 8 [(8,false,100000),(20,true,100001)]
  (.force 9 [(9,false,100000),(20,true,100001)]
  (.force 16 [(16,false,100000),(20,true,100001)]
  (.force 18 [(18,false,100000),(20,true,100001)]
  .done)))))
  (.split 30
  (.force 0 [(30,false,100000),(0,true,100001)]
  (.force 5 [(30,false,100000),(5,true,100001)]
  (.force 19 [(30,false,100000),(19,true,100001)]
  (.force 21 [(30,false,100000),(21,true,100001)]
  .done))))
  (.split 26
  (.force 2 [(2,false,100000),(26,true,100001)]
  (.force 21 [(21,false,100000),(26,true,100001)]
  (.force 23 [(23,false,100000),(26,true,100001)]
  .done)))
  (.split 7
  (.force 2 [(2,false,100000),(7,true,100001)]
  (.force 8 [(8,false,100000),(7,true,100001)]
  .done))
  (.split 25
  (.force 12 [(25,false,100000),(12,true,100001)]
  .done)
  .done)))))))))))

theorem v11 : check (panel ⟨true,true,false,true,false⟩) [] t11 [] [] = true := by decide +kernel

def t12 : Tree :=
  (.split 19
  (.force 0 [(0,false,100000),(19,true,100001)]
  (.force 1 [(1,false,100000),(19,true,100001)]
  (.force 2 [(2,false,100000),(19,true,100001)]
  (.force 3 [(3,false,100000),(19,true,100001)]
  (.force 4 [(4,false,100000),(19,true,100001)]
  (.force 5 [(5,false,100000),(19,true,100001)]
  (.force 6 [(6,false,100000),(19,true,100001)]
  (.force 7 [(7,false,100000),(19,true,100001)]
  (.force 8 [(8,false,100000),(19,true,100001)]
  (.force 9 [(9,false,100000),(19,true,100001)]
  (.force 10 [(10,false,100000),(19,true,100001)]
  .done)))))))))))
  (.split 17
  (.force 0 [(0,false,100000),(17,true,100001)]
  (.force 2 [(2,false,100000),(17,true,100001)]
  (.force 3 [(3,false,100000),(17,true,100001)]
  (.force 4 [(4,false,100000),(17,true,100001)]
  (.force 5 [(5,false,100000),(17,true,100001)]
  (.force 6 [(6,false,100000),(17,true,100001)]
  (.force 7 [(7,false,100000),(17,true,100001)]
  (.force 8 [(8,false,100000),(17,true,100001)]
  (.force 9 [(9,false,100000),(17,true,100001)]
  (.force 10 [(10,false,100000),(17,true,100001)]
  .done))))))))))
  (.split 29
  (.force 3 [(3,false,100000),(29,true,100001)]
  (.force 4 [(4,false,100000),(29,true,100001)]
  (.force 5 [(5,false,100000),(29,true,100001)]
  (.force 6 [(6,false,100000),(29,true,100001)]
  (.force 7 [(7,false,100000),(29,true,100001)]
  (.force 10 [(10,false,100000),(29,true,100001)]
  (.force 13 [(13,false,100000),(29,true,100001)]
  (.force 20 [(20,false,100000),(29,true,100001)]
  (.force 21 [(21,false,100000),(29,true,100001)]
  .done)))))))))
  (.split 24
  (.force 3 [(3,false,100000),(24,true,100001)]
  (.force 4 [(4,false,100000),(24,true,100001)]
  (.force 5 [(5,false,100000),(24,true,100001)]
  (.force 6 [(6,false,100000),(24,true,100001)]
  (.force 7 [(7,false,100000),(24,true,100001)]
  (.force 10 [(10,false,100000),(24,true,100001)]
  (.force 11 [(11,false,100000),(24,true,100001)]
  (.force 12 [(12,false,100000),(24,true,100001)]
  .done))))))))
  (.split 15
  (.force 3 [(3,false,100000),(15,true,100001)]
  (.force 4 [(4,false,100000),(15,true,100001)]
  (.force 5 [(5,false,100000),(15,true,100001)]
  (.force 6 [(6,false,100000),(15,true,100001)]
  (.force 7 [(7,false,100000),(15,true,100001)]
  (.force 10 [(10,false,100000),(15,true,100001)]
  (.force 11 [(11,false,100000),(15,true,100001)]
  .done)))))))
  (.split 14
  (.force 3 [(3,false,100000),(14,true,100001)]
  (.force 4 [(4,false,100000),(14,true,100001)]
  (.force 5 [(5,false,100000),(14,true,100001)]
  (.force 6 [(6,false,100000),(14,true,100001)]
  (.force 7 [(7,false,100000),(14,true,100001)]
  (.force 10 [(10,false,100000),(14,true,100001)]
  .done))))))
  (.split 27
  (.force 1 [(27,false,100000),(1,true,100001)]
  (.force 3 [(27,false,100000),(3,true,100001)]
  (.force 4 [(27,false,100000),(4,true,100001)]
  (.force 6 [(27,false,100000),(6,true,100001)]
  (.force 10 [(27,false,100000),(10,true,100001)]
  .done)))))
  (.split 0
  (.force 2 [(2,false,100000),(0,true,100001)]
  (.force 3 [(3,false,100000),(0,true,100001)]
  (.force 4 [(4,false,100000),(0,true,100001)]
  (.force 5 [(5,false,100000),(0,true,100001)]
  .done))))
  (.split 11
  (.force 3 [(3,false,100000),(11,true,100001)]
  (.force 4 [(4,false,100000),(11,true,100001)]
  (.force 6 [(6,false,100000),(11,true,100001)]
  .done)))
  (.split 12
  (.force 1 [(12,false,100000),(1,true,100001)]
  (.force 3 [(12,false,100000),(3,true,100001)]
  .done))
  (.split 20
  (.force 7 [(7,false,100000),(20,true,100001)]
  .done)
  .done)))))))))))

theorem v12 : check (panel ⟨false,false,true,true,false⟩) [] t12 [] [] = true := by decide +kernel

def t13 : Tree :=
  (.split 19
  (.force 0 [(0,false,100000),(19,true,100001)]
  (.force 2 [(2,false,100000),(19,true,100001)]
  (.force 3 [(3,false,100000),(19,true,100001)]
  (.force 4 [(4,false,100000),(19,true,100001)]
  (.force 5 [(5,false,100000),(19,true,100001)]
  (.force 6 [(6,false,100000),(19,true,100001)]
  (.force 7 [(7,false,100000),(19,true,100001)]
  (.force 8 [(8,false,100000),(19,true,100001)]
  (.force 9 [(9,false,100000),(19,true,100001)]
  (.force 10 [(10,false,100000),(19,true,100001)]
  (.force 11 [(11,false,100000),(19,true,100001)]
  .done)))))))))))
  (.split 29
  (.force 0 [(0,false,100000),(29,true,100001)]
  (.force 2 [(2,false,100000),(29,true,100001)]
  (.force 3 [(3,false,100000),(29,true,100001)]
  (.force 4 [(4,false,100000),(29,true,100001)]
  (.force 5 [(5,false,100000),(29,true,100001)]
  (.force 6 [(6,false,100000),(29,true,100001)]
  (.force 7 [(7,false,100000),(29,true,100001)]
  (.force 8 [(8,false,100000),(29,true,100001)]
  (.force 9 [(9,false,100000),(29,true,100001)]
  (.force 10 [(10,false,100000),(29,true,100001)]
  .done))))))))))
  (.split 24
  (.force 0 [(0,false,100000),(24,true,100001)]
  (.force 2 [(2,false,100000),(24,true,100001)]
  (.force 3 [(3,false,100000),(24,true,100001)]
  (.force 4 [(4,false,100000),(24,true,100001)]
  (.force 5 [(5,false,100000),(24,true,100001)]
  (.force 6 [(6,false,100000),(24,true,100001)]
  (.force 7 [(7,false,100000),(24,true,100001)]
  (.force 8 [(8,false,100000),(24,true,100001)]
  (.force 9 [(9,false,100000),(24,true,100001)]
  .done)))))))))
  (.split 15
  (.force 0 [(0,false,100000),(15,true,100001)]
  (.force 2 [(2,false,100000),(15,true,100001)]
  (.force 3 [(3,false,100000),(15,true,100001)]
  (.force 4 [(4,false,100000),(15,true,100001)]
  (.force 5 [(5,false,100000),(15,true,100001)]
  (.force 6 [(6,false,100000),(15,true,100001)]
  (.force 7 [(7,false,100000),(15,true,100001)]
  (.force 8 [(8,false,100000),(15,true,100001)]
  .done))))))))
  (.split 14
  (.force 0 [(0,false,100000),(14,true,100001)]
  (.force 2 [(2,false,100000),(14,true,100001)]
  (.force 3 [(3,false,100000),(14,true,100001)]
  (.force 4 [(4,false,100000),(14,true,100001)]
  (.force 5 [(5,false,100000),(14,true,100001)]
  (.force 6 [(6,false,100000),(14,true,100001)]
  (.force 7 [(7,false,100000),(14,true,100001)]
  .done)))))))
  (.split 27
  (.force 0 [(27,false,100000),(0,true,100001)]
  (.force 1 [(27,false,100000),(1,true,100001)]
  (.force 2 [(27,false,100000),(2,true,100001)]
  (.force 3 [(27,false,100000),(3,true,100001)]
  (.force 4 [(27,false,100000),(4,true,100001)]
  (.force 6 [(27,false,100000),(6,true,100001)]
  .done))))))
  (.split 11
  (.force 0 [(0,false,100000),(11,true,100001)]
  (.force 2 [(2,false,100000),(11,true,100001)]
  (.force 3 [(3,false,100000),(11,true,100001)]
  (.force 4 [(4,false,100000),(11,true,100001)]
  (.force 6 [(6,false,100000),(11,true,100001)]
  .done)))))
  (.split 12
  (.force 0 [(12,false,100000),(0,true,100001)]
  (.force 1 [(12,false,100000),(1,true,100001)]
  (.force 2 [(12,false,100000),(2,true,100001)]
  (.force 3 [(12,false,100000),(3,true,100001)]
  .done))))
  (.split 20
  (.force 2 [(2,false,100000),(20,true,100001)]
  (.force 7 [(7,false,100000),(20,true,100001)]
  (.force 8 [(8,false,100000),(20,true,100001)]
  .done)))
  (.split 1
  (.force 2 [(2,false,100000),(1,true,100001)]
  (.force 7 [(7,false,100000),(1,true,100001)]
  .done))
  (.split 26
  (.force 2 [(2,false,100000),(26,true,100001)]
  .done)
  .done)))))))))))

theorem v13 : check (panel ⟨true,false,true,true,false⟩) [] t13 [] [] = true := by decide +kernel

def t14 : Tree :=
  (.split 19
  (.force 0 [(0,false,100000),(19,true,100001)]
  (.force 2 [(2,false,100000),(19,true,100001)]
  (.force 3 [(3,false,100000),(19,true,100001)]
  (.force 4 [(4,false,100000),(19,true,100001)]
  (.force 5 [(5,false,100000),(19,true,100001)]
  (.force 8 [(8,false,100000),(19,true,100001)]
  (.force 9 [(9,false,100000),(19,true,100001)]
  (.force 10 [(10,false,100000),(19,true,100001)]
  (.force 11 [(11,false,100000),(19,true,100001)]
  (.force 12 [(12,false,100000),(19,true,100001)]
  (.force 16 [(16,false,100000),(19,true,100001)]
  .done)))))))))))
  (.split 1
  (.force 3 [(3,false,100000),(1,true,100001)]
  (.force 4 [(4,false,100000),(1,true,100001)]
  (.force 5 [(5,false,100000),(1,true,100001)]
  (.force 6 [(6,false,100000),(1,true,100001)]
  (.force 7 [(7,false,100000),(1,true,100001)]
  (.force 10 [(10,false,100000),(1,true,100001)]
  (.force 13 [(13,false,100000),(1,true,100001)]
  (.force 20 [(20,false,100000),(1,true,100001)]
  (.force 21 [(21,false,100000),(1,true,100001)]
  (.force 22 [(22,false,100000),(1,true,100001)]
  .done))))))))))
  (.split 24
  (.force 3 [(3,false,100000),(24,true,100001)]
  (.force 4 [(4,false,100000),(24,true,100001)]
  (.force 5 [(5,false,100000),(24,true,100001)]
  (.force 10 [(10,false,100000),(24,true,100001)]
  (.force 11 [(11,false,100000),(24,true,100001)]
  (.force 12 [(12,false,100000),(24,true,100001)]
  (.force 20 [(20,false,100000),(24,true,100001)]
  (.force 21 [(21,false,100000),(24,true,100001)]
  (.force 22 [(22,false,100000),(24,true,100001)]
  .done)))))))))
  (.split 29
  (.force 3 [(3,false,100000),(29,true,100001)]
  (.force 4 [(4,false,100000),(29,true,100001)]
  (.force 5 [(5,false,100000),(29,true,100001)]
  (.force 10 [(10,false,100000),(29,true,100001)]
  (.force 20 [(20,false,100000),(29,true,100001)]
  (.force 21 [(21,false,100000),(29,true,100001)]
  (.force 22 [(22,false,100000),(29,true,100001)]
  (.force 26 [(26,false,100000),(29,true,100001)]
  .done))))))))
  (.split 17
  (.force 0 [(0,false,100000),(17,true,100001)]
  (.force 2 [(2,false,100000),(17,true,100001)]
  (.force 3 [(3,false,100000),(17,true,100001)]
  (.force 4 [(4,false,100000),(17,true,100001)]
  (.force 5 [(5,false,100000),(17,true,100001)]
  (.force 8 [(8,false,100000),(17,true,100001)]
  (.force 9 [(9,false,100000),(17,true,100001)]
  .done)))))))
  (.split 14
  (.force 3 [(3,false,100000),(14,true,100001)]
  (.force 4 [(4,false,100000),(14,true,100001)]
  (.force 5 [(5,false,100000),(14,true,100001)]
  (.force 6 [(6,false,100000),(14,true,100001)]
  (.force 7 [(7,false,100000),(14,true,100001)]
  (.force 10 [(10,false,100000),(14,true,100001)]
  .done))))))
  (.split 27
  (.force 3 [(27,false,100000),(3,true,100001)]
  (.force 4 [(27,false,100000),(4,true,100001)]
  (.force 10 [(27,false,100000),(10,true,100001)]
  (.force 20 [(27,false,100000),(20,true,100001)]
  (.force 21 [(27,false,100000),(21,true,100001)]
  .done)))))
  (.split 15
  (.force 3 [(3,false,100000),(15,true,100001)]
  (.force 4 [(4,false,100000),(15,true,100001)]
  (.force 6 [(6,false,100000),(15,true,100001)]
  (.force 7 [(7,false,100000),(15,true,100001)]
  .done))))
  (.split 0
  (.force 2 [(2,false,100000),(0,true,100001)]
  (.force 3 [(3,false,100000),(0,true,100001)]
  (.force 4 [(4,false,100000),(0,true,100001)]
  .done)))
  (.split 11
  (.force 3 [(3,false,100000),(11,true,100001)]
  (.force 4 [(4,false,100000),(11,true,100001)]
  .done))
  (.split 12
  (.force 3 [(12,false,100000),(3,true,100001)]
  .done)
  .done)))))))))))

theorem v14 : check (panel ⟨false,true,true,true,false⟩) [] t14 [] [] = true := by decide +kernel

def t15 : Tree :=
  (.split 24
  (.force 0 [(0,false,100000),(24,true,100001)]
  (.force 2 [(2,false,100000),(24,true,100001)]
  (.force 3 [(3,false,100000),(24,true,100001)]
  (.force 4 [(4,false,100000),(24,true,100001)]
  (.force 5 [(5,false,100000),(24,true,100001)]
  (.force 8 [(8,false,100000),(24,true,100001)]
  (.force 9 [(9,false,100000),(24,true,100001)]
  (.force 10 [(10,false,100000),(24,true,100001)]
  (.force 11 [(11,false,100000),(24,true,100001)]
  (.force 12 [(12,false,100000),(24,true,100001)]
  (.force 16 [(16,false,100000),(24,true,100001)]
  .done)))))))))))
  (.split 1
  (.force 0 [(0,false,100000),(1,true,100001)]
  (.force 2 [(2,false,100000),(1,true,100001)]
  (.force 3 [(3,false,100000),(1,true,100001)]
  (.force 4 [(4,false,100000),(1,true,100001)]
  (.force 5 [(5,false,100000),(1,true,100001)]
  (.force 6 [(6,false,100000),(1,true,100001)]
  (.force 7 [(7,false,100000),(1,true,100001)]
  (.force 8 [(8,false,100000),(1,true,100001)]
  (.force 9 [(9,false,100000),(1,true,100001)]
  (.force 10 [(10,false,100000),(1,true,100001)]
  .done))))))))))
  (.split 29
  (.force 0 [(0,false,100000),(29,true,100001)]
  (.force 2 [(2,false,100000),(29,true,100001)]
  (.force 3 [(3,false,100000),(29,true,100001)]
  (.force 4 [(4,false,100000),(29,true,100001)]
  (.force 5 [(5,false,100000),(29,true,100001)]
  (.force 8 [(8,false,100000),(29,true,100001)]
  (.force 9 [(9,false,100000),(29,true,100001)]
  (.force 10 [(10,false,100000),(29,true,100001)]
  (.force 16 [(16,false,100000),(29,true,100001)]
  .done)))))))))
  (.split 19
  (.force 0 [(0,false,100000),(19,true,100001)]
  (.force 2 [(2,false,100000),(19,true,100001)]
  (.force 3 [(3,false,100000),(19,true,100001)]
  (.force 4 [(4,false,100000),(19,true,100001)]
  (.force 5 [(5,false,100000),(19,true,100001)]
  (.force 8 [(8,false,100000),(19,true,100001)]
  (.force 9 [(9,false,100000),(19,true,100001)]
  (.force 10 [(10,false,100000),(19,true,100001)]
  .done))))))))
  (.split 14
  (.force 0 [(0,false,100000),(14,true,100001)]
  (.force 2 [(2,false,100000),(14,true,100001)]
  (.force 3 [(3,false,100000),(14,true,100001)]
  (.force 4 [(4,false,100000),(14,true,100001)]
  (.force 5 [(5,false,100000),(14,true,100001)]
  (.force 6 [(6,false,100000),(14,true,100001)]
  (.force 7 [(7,false,100000),(14,true,100001)]
  .done)))))))
  (.split 15
  (.force 0 [(0,false,100000),(15,true,100001)]
  (.force 2 [(2,false,100000),(15,true,100001)]
  (.force 3 [(3,false,100000),(15,true,100001)]
  (.force 4 [(4,false,100000),(15,true,100001)]
  (.force 6 [(6,false,100000),(15,true,100001)]
  (.force 7 [(7,false,100000),(15,true,100001)]
  .done))))))
  (.split 11
  (.force 0 [(0,false,100000),(11,true,100001)]
  (.force 2 [(2,false,100000),(11,true,100001)]
  (.force 3 [(3,false,100000),(11,true,100001)]
  (.force 4 [(4,false,100000),(11,true,100001)]
  (.force 8 [(8,false,100000),(11,true,100001)]
  .done)))))
  (.split 27
  (.force 0 [(27,false,100000),(0,true,100001)]
  (.force 2 [(27,false,100000),(2,true,100001)]
  (.force 3 [(27,false,100000),(3,true,100001)]
  (.force 4 [(27,false,100000),(4,true,100001)]
  .done))))
  (.split 12
  (.force 0 [(12,false,100000),(0,true,100001)]
  (.force 2 [(12,false,100000),(2,true,100001)]
  (.force 3 [(12,false,100000),(3,true,100001)]
  .done)))
  (.split 20
  (.force 2 [(2,false,100000),(20,true,100001)]
  (.force 8 [(8,false,100000),(20,true,100001)]
  .done))
  (.split 6
  (.force 0 [(6,false,100000),(0,true,100001)]
  .done)
  .done)))))))))))

theorem v15 : check (panel ⟨true,true,true,true,false⟩) [] t15 [] [] = true := by decide +kernel

def t16 : Tree :=
  (.split 19
  (.force 0 [(0,false,100000),(19,true,100001)]
  (.force 2 [(2,false,100000),(19,true,100001)]
  (.force 3 [(3,false,100000),(19,true,100001)]
  (.force 4 [(4,false,100000),(19,true,100001)]
  (.force 6 [(6,false,100000),(19,true,100001)]
  (.force 7 [(7,false,100000),(19,true,100001)]
  (.force 8 [(8,false,100000),(19,true,100001)]
  (.force 9 [(9,false,100000),(19,true,100001)]
  (.force 10 [(10,false,100000),(19,true,100001)]
  (.force 11 [(11,false,100000),(19,true,100001)]
  (.force 12 [(12,false,100000),(19,true,100001)]
  .done)))))))))))
  (.split 31
  (.force 1 [(31,false,100000),(1,true,100001)]
  (.force 3 [(31,false,100000),(3,true,100001)]
  (.force 4 [(31,false,100000),(4,true,100001)]
  (.force 5 [(31,false,100000),(5,true,100001)]
  (.force 6 [(31,false,100000),(6,true,100001)]
  (.force 10 [(31,false,100000),(10,true,100001)]
  (.force 11 [(31,false,100000),(11,true,100001)]
  (.force 12 [(31,false,100000),(12,true,100001)]
  (.force 13 [(31,false,100000),(13,true,100001)]
  (.force 14 [(31,false,100000),(14,true,100001)]
  .done))))))))))
  (.split 17
  (.force 0 [(0,false,100000),(17,true,100001)]
  (.force 2 [(2,false,100000),(17,true,100001)]
  (.force 3 [(3,false,100000),(17,true,100001)]
  (.force 4 [(4,false,100000),(17,true,100001)]
  (.force 6 [(6,false,100000),(17,true,100001)]
  (.force 7 [(7,false,100000),(17,true,100001)]
  (.force 8 [(8,false,100000),(17,true,100001)]
  (.force 9 [(9,false,100000),(17,true,100001)]
  (.force 10 [(10,false,100000),(17,true,100001)]
  .done)))))))))
  (.split 5
  (.force 3 [(3,false,100000),(5,true,100001)]
  (.force 4 [(4,false,100000),(5,true,100001)]
  (.force 6 [(6,false,100000),(5,true,100001)]
  (.force 7 [(7,false,100000),(5,true,100001)]
  (.force 10 [(10,false,100000),(5,true,100001)]
  (.force 11 [(11,false,100000),(5,true,100001)]
  (.force 12 [(12,false,100000),(5,true,100001)]
  (.force 13 [(13,false,100000),(5,true,100001)]
  .done))))))))
  (.split 0
  (.force 2 [(2,false,100000),(0,true,100001)]
  (.force 3 [(3,false,100000),(0,true,100001)]
  (.force 4 [(4,false,100000),(0,true,100001)]
  (.force 6 [(6,false,100000),(0,true,100001)]
  (.force 7 [(7,false,100000),(0,true,100001)]
  (.force 8 [(8,false,100000),(0,true,100001)]
  (.force 9 [(9,false,100000),(0,true,100001)]
  .done)))))))
  (.split 25
  (.force 1 [(25,false,100000),(1,true,100001)]
  (.force 4 [(25,false,100000),(4,true,100001)]
  (.force 10 [(25,false,100000),(10,true,100001)]
  (.force 12 [(25,false,100000),(12,true,100001)]
  (.force 13 [(25,false,100000),(13,true,100001)]
  (.force 15 [(25,false,100000),(15,true,100001)]
  .done))))))
  (.split 20
  (.force 7 [(7,false,100000),(20,true,100001)]
  (.force 23 [(23,false,100000),(20,true,100001)]
  (.force 26 [(26,false,100000),(20,true,100001)]
  (.force 22 [(22,false,100000),(20,true,100001)]
  (.force 30 [(30,false,100000),(20,true,100001)]
  .done)))))
  (.split 2
  (.force 7 [(7,false,100000),(2,true,100001)]
  (.force 8 [(8,false,100000),(2,true,100001)]
  (.force 9 [(9,false,100000),(2,true,100001)]
  (.force 16 [(16,false,100000),(2,true,100001)]
  .done))))
  (.split 1
  (.force 7 [(7,false,100000),(1,true,100001)]
  (.force 23 [(23,false,100000),(1,true,100001)]
  (.force 22 [(22,false,100000),(1,true,100001)]
  .done)))
  (.split 18
  (.force 9 [(9,false,100000),(18,true,100001)]
  (.force 16 [(16,false,100000),(18,true,100001)]
  .done))
  (.split 22
  (.force 29 [(22,false,100000),(29,true,100001)]
  .done)
  .done)))))))))))

theorem v16 : check (panel ⟨false,false,false,false,true⟩) [] t16 [] [] = true := by decide +kernel

def t17 : Tree :=
  (.split 5
  (.force 0 [(0,false,100000),(5,true,100001)]
  (.force 2 [(2,false,100000),(5,true,100001)]
  (.force 3 [(3,false,100000),(5,true,100001)]
  (.force 4 [(4,false,100000),(5,true,100001)]
  (.force 6 [(6,false,100000),(5,true,100001)]
  (.force 7 [(7,false,100000),(5,true,100001)]
  (.force 8 [(8,false,100000),(5,true,100001)]
  (.force 9 [(9,false,100000),(5,true,100001)]
  (.force 10 [(10,false,100000),(5,true,100001)]
  (.force 11 [(11,false,100000),(5,true,100001)]
  (.force 12 [(12,false,100000),(5,true,100001)]
  .done)))))))))))
  (.split 31
  (.force 0 [(31,false,100000),(0,true,100001)]
  (.force 1 [(31,false,100000),(1,true,100001)]
  (.force 2 [(31,false,100000),(2,true,100001)]
  (.force 3 [(31,false,100000),(3,true,100001)]
  (.force 4 [(31,false,100000),(4,true,100001)]
  (.force 6 [(31,false,100000),(6,true,100001)]
  (.force 8 [(31,false,100000),(8,true,100001)]
  (.force 9 [(31,false,100000),(9,true,100001)]
  (.force 10 [(31,false,100000),(10,true,100001)]
  (.force 11 [(31,false,100000),(11,true,100001)]
  .done))))))))))
  (.split 20
  (.force 2 [(2,false,100000),(20,true,100001)]
  (.force 7 [(7,false,100000),(20,true,100001)]
  (.force 8 [(8,false,100000),(20,true,100001)]
  (.force 9 [(9,false,100000),(20,true,100001)]
  (.force 16 [(16,false,100000),(20,true,100001)]
  (.force 18 [(18,false,100000),(20,true,100001)]
  (.force 23 [(23,false,100000),(20,true,100001)]
  (.force 25 [(25,false,100000),(20,true,100001)]
  (.force 26 [(26,false,100000),(20,true,100001)]
  .done)))))))))
  (.split 1
  (.force 2 [(2,false,100000),(1,true,100001)]
  (.force 7 [(7,false,100000),(1,true,100001)]
  (.force 8 [(8,false,100000),(1,true,100001)]
  (.force 9 [(9,false,100000),(1,true,100001)]
  (.force 19 [(19,false,100000),(1,true,100001)]
  (.force 23 [(23,false,100000),(1,true,100001)]
  (.force 25 [(25,false,100000),(1,true,100001)]
  (.force 22 [(22,false,100000),(1,true,100001)]
  .done))))))))
  (.split 25
  (.force 4 [(25,false,100000),(4,true,100001)]
  (.force 10 [(25,false,100000),(10,true,100001)]
  (.force 12 [(25,false,100000),(12,true,100001)]
  (.force 13 [(25,false,100000),(13,true,100001)]
  (.force 15 [(25,false,100000),(15,true,100001)]
  (.force 16 [(25,false,100000),(16,true,100001)]
  (.force 24 [(25,false,100000),(24,true,100001)]
  .done)))))))
  (.split 22
  (.force 29 [(22,false,100000),(29,true,100001)]
  (.split 27
  (.force 14 [(14,true,5),(22,false,2),(27,false,2)]
  (.split 15
  (.force 2 [(2,false,100000),(15,true,100001)]
  (.force 4 [(4,true,38),(15,true,16),(22,false,31),(27,false,15)]
  (.force 13 [(13,true,54),(22,false,27),(27,false,18)]
  (.split 26
  (.force 28 [(15,true,11),(22,false,35),(26,true,42),(28,false,12)]
  .done)
  .done))))
  (.split 13
  (.force 23 [(23,false,100000),(13,true,100001)]
  (.force 28 [(13,true,21),(27,false,48),(28,true,30)]
  (.split 12
  (.force 2 [(2,false,100000),(12,true,100001)]
  .done)
  .done)))
  (.split 12
  (.force 2 [(2,false,100000),(12,true,100001)]
  (.force 26 [(12,true,2),(22,false,3),(26,true,3),(27,false,1)]
  .done))
  (.split 4
  (.force 28 [(4,true,53),(22,false,31),(28,false,16)]
  .done)
  .done)))))
  (.split 2
  (.force 12 [(2,false,100000),(12,true,100001)]
  (.force 15 [(2,false,100000),(15,true,100001)]
  (.split 4
  (.force 28 [(4,true,53),(22,false,31),(28,false,16)]
  (.split 21
  (.force 32 [(4,true,52),(21,false,8),(22,false,11),(32,false,30)]
  .done)
  .done))
  (.split 23
  (.force 13 [(23,false,100000),(13,true,100001)]
  .done)
  .done))))
  (.split 28
  (.force 4 [(4,true,53),(22,false,31),(28,false,16)]
  (.split 26
  (.force 15 [(15,true,11),(22,false,35),(26,true,42),(28,false,12)]
  (.split 23
  (.force 13 [(23,false,100000),(13,true,100001)]
  .done)
  .done))
  (.split 23
  (.force 13 [(23,false,100000),(13,true,100001)]
  .done)
  .done)))
  (.split 13
  (.force 23 [(23,false,100000),(13,true,100001)]
  (.split 32
  (.split 4
  (.force 21 [(4,true,52),(21,false,8),(22,false,11),(32,false,30)]
  .done)
  .done)
  .done))
  (.split 32
  (.split 21
  (.force 4 [(4,true,52),(21,false,8),(22,false,11),(32,false,30)]
  .done)
  .done)
  .done))))))
  (.split 2
  (.force 12 [(2,false,100000),(12,true,100001)]
  (.force 15 [(2,false,100000),(15,true,100001)]
  (.split 13
  (.force 23 [(23,false,100000),(13,true,100001)]
  (.split 27
  (.force 28 [(13,true,21),(27,false,48),(28,true,30)]
  (.split 19
  (.force 7 [(2,false,48),(13,true,41),(19,true,10),(27,false,1)]
  .done)
  .done))
  (.split 7
  (.split 4
  (.force 19 [(2,false,48),(4,true,21),(13,true,17),(19,true,13)]
  .done)
  .done)
  .done)))
  (.split 28
  (.split 29
  (.force 27 [(27,false,48),(28,true,37),(29,true,15)]
  (.force 32 [(28,true,17),(29,true,35),(32,false,48)]
  .done))
  (.split 4
  (.force 27 [(4,true,20),(27,false,48),(28,true,32)]
  .done)
  .done))
  (.split 7
  (.split 4
  (.split 19
  (.force 10 [(2,false,47),(4,true,36),(7,false,1),(10,true,7),(19,true,9)]
  .done)
  .done)
  .done)
  .done)))))
  (.split 13
  (.force 23 [(23,false,100000),(13,true,100001)]
  (.split 28
  (.force 27 [(13,true,21),(27,false,48),(28,true,30)]
  (.split 32
  (.force 29 [(28,true,17),(29,true,35),(32,false,48)]
  (.split 7
  (.force 4 [(4,true,355),(7,false,12),(13,true,132),(28,true,19),(32,false,481)]
  .done)
  .done))
  (.split 29
  (.split 15
  (.split 14
  (.split 9
  (.force 7 [(7,false,689),(9,false,4308),(14,true,3948),(15,true,287),(29,true,767)]
  .done)
  .done)
  .done)
  .done)
  .done)))
  (.split 32
  (.split 29
  (.force 15 [(13,true,44),(15,true,5),(29,true,1),(32,false,49)]
  (.split 7
  (.split 4
  (.force 14 [(4,true,30),(7,false,4),(14,true,20),(32,false,45)]
  .done)
  .done)
  .done))
  (.split 7
  (.split 4
  (.force 14 [(4,true,28),(7,false,4),(13,true,6),(14,true,17),(32,false,46)]
  .done)
  .done)
  .done))
  (.split 29
  (.split 15
  (.split 14
  (.split 9
  (.force 7 [(7,false,689),(9,false,4308),(14,true,3948),(15,true,287),(29,true,767)]
  .done)
  .done)
  .done)
  .done)
  .done))))
  (.split 28
  (.split 29
  (.force 27 [(27,false,48),(28,true,37),(29,true,15)]
  (.force 32 [(28,true,17),(29,true,35),(32,false,48)]
  (.split 14
  (.split 23
  (.force 7 [(7,false,64),(14,true,429),(23,false,432),(29,true,74)]
  .done)
  .done)
  .done)))
  (.split 4
  (.force 27 [(4,true,20),(27,false,48),(28,true,32)]
  (.split 32
  (.split 7
  (.force 15 [(4,true,45),(7,false,1),(15,true,3),(28,true,3),(32,false,49)]
  .done)
  .done)
  .done))
  (.split 27
  (.split 23
  (.split 14
  (.split 10
  (.force 7 [(7,false,77),(10,true,5),(14,true,498),(23,false,351),(27,false,70)]
  .done)
  .done)
  .done)
  .done)
  .done)))
  (.split 14
  (.split 7
  (.split 29
  (.force 23 [(7,false,64),(14,true,429),(23,false,432),(29,true,74)]
  (.split 32
  (.force 15 [(7,false,48),(14,true,363),(15,true,74),(29,true,68),(32,false,446)]
  .done)
  .done))
  (.split 27
  (.split 23
  (.force 4 [(4,true,1),(7,false,8),(14,true,50),(23,false,35),(27,false,7)]
  .done)
  .done)
  .done))
  (.split 29
  (.split 23
  (.split 21
  (.force 15 [(14,true,1993),(15,true,1031),(21,true,1269),(23,false,4997),(29,true,709)]
  .done)
  .done)
  .done)
  .done))
  (.split 32
  (.split 21
  (.split 10
  (.split 7
  (.force 4 [(4,true,360),(7,false,12),(10,true,101),(21,true,42),(32,false,485)]
  .done)
  .done)
  .done)
  .done)
  .done)))))))))))

theorem v17 : check (panel ⟨true,false,false,false,true⟩) [] t17 [] [] = true := by decide +kernel

def t18 : Tree :=
  (.split 19
  (.force 0 [(0,false,100000),(19,true,100001)]
  (.force 2 [(2,false,100000),(19,true,100001)]
  (.force 3 [(3,false,100000),(19,true,100001)]
  (.force 4 [(4,false,100000),(19,true,100001)]
  (.force 8 [(8,false,100000),(19,true,100001)]
  (.force 9 [(9,false,100000),(19,true,100001)]
  (.force 10 [(10,false,100000),(19,true,100001)]
  (.force 11 [(11,false,100000),(19,true,100001)]
  (.force 12 [(12,false,100000),(19,true,100001)]
  (.force 16 [(16,false,100000),(19,true,100001)]
  (.force 17 [(17,false,100000),(19,true,100001)]
  .done)))))))))))
  (.split 1
  (.force 3 [(3,false,100000),(1,true,100001)]
  (.force 4 [(4,false,100000),(1,true,100001)]
  (.force 6 [(6,false,100000),(1,true,100001)]
  (.force 7 [(7,false,100000),(1,true,100001)]
  (.force 10 [(10,false,100000),(1,true,100001)]
  (.force 11 [(11,false,100000),(1,true,100001)]
  (.force 12 [(12,false,100000),(1,true,100001)]
  (.force 13 [(13,false,100000),(1,true,100001)]
  (.force 14 [(14,false,100000),(1,true,100001)]
  (.force 15 [(15,false,100000),(1,true,100001)]
  .done))))))))))
  (.split 17
  (.force 0 [(0,false,100000),(17,true,100001)]
  (.force 2 [(2,false,100000),(17,true,100001)]
  (.force 3 [(3,false,100000),(17,true,100001)]
  (.force 4 [(4,false,100000),(17,true,100001)]
  (.force 8 [(8,false,100000),(17,true,100001)]
  (.force 9 [(9,false,100000),(17,true,100001)]
  (.force 10 [(10,false,100000),(17,true,100001)]
  (.force 11 [(11,false,100000),(17,true,100001)]
  (.force 12 [(12,false,100000),(17,true,100001)]
  .done)))))))))
  (.split 5
  (.force 3 [(3,false,100000),(5,true,100001)]
  (.force 4 [(4,false,100000),(5,true,100001)]
  (.force 10 [(10,false,100000),(5,true,100001)]
  (.force 11 [(11,false,100000),(5,true,100001)]
  (.force 12 [(12,false,100000),(5,true,100001)]
  (.force 20 [(20,false,100000),(5,true,100001)]
  (.force 21 [(21,false,100000),(5,true,100001)]
  (.force 22 [(22,false,100000),(5,true,100001)]
  .done))))))))
  (.split 31
  (.force 3 [(31,false,100000),(3,true,100001)]
  (.force 4 [(31,false,100000),(4,true,100001)]
  (.force 10 [(31,false,100000),(10,true,100001)]
  (.force 11 [(31,false,100000),(11,true,100001)]
  (.force 12 [(31,false,100000),(12,true,100001)]
  (.force 20 [(31,false,100000),(20,true,100001)]
  (.force 21 [(31,false,100000),(21,true,100001)]
  .done)))))))
  (.split 14
  (.force 3 [(3,false,100000),(14,true,100001)]
  (.force 4 [(4,false,100000),(14,true,100001)]
  (.force 6 [(6,false,100000),(14,true,100001)]
  (.force 7 [(7,false,100000),(14,true,100001)]
  (.force 10 [(10,false,100000),(14,true,100001)]
  (.force 11 [(11,false,100000),(14,true,100001)]
  .done))))))
  (.split 0
  (.force 2 [(2,false,100000),(0,true,100001)]
  (.force 3 [(3,false,100000),(0,true,100001)]
  (.force 4 [(4,false,100000),(0,true,100001)]
  (.force 8 [(8,false,100000),(0,true,100001)]
  (.force 9 [(9,false,100000),(0,true,100001)]
  .done)))))
  (.split 15
  (.force 3 [(15,false,100000),(3,true,100001)]
  (.force 4 [(15,false,100000),(4,true,100001)]
  (.force 7 [(15,false,100000),(7,true,100001)]
  (.force 10 [(15,false,100000),(10,true,100001)]
  .done))))
  (.split 20
  (.force 23 [(23,false,100000),(20,true,100001)]
  (.force 25 [(25,false,100000),(20,true,100001)]
  (.force 26 [(26,false,100000),(20,true,100001)]
  .done)))
  (.split 2
  (.force 8 [(8,false,100000),(2,true,100001)]
  (.force 9 [(9,false,100000),(2,true,100001)]
  .done))
  (.split 6
  (.force 3 [(6,false,100000),(3,true,100001)]
  .done)
  .done)))))))))))

theorem v18 : check (panel ⟨false,true,false,false,true⟩) [] t18 [] [] = true := by decide +kernel

def t19 : Tree :=
  (.split 5
  (.force 0 [(0,false,100000),(5,true,100001)]
  (.force 2 [(2,false,100000),(5,true,100001)]
  (.force 3 [(3,false,100000),(5,true,100001)]
  (.force 4 [(4,false,100000),(5,true,100001)]
  (.force 8 [(8,false,100000),(5,true,100001)]
  (.force 9 [(9,false,100000),(5,true,100001)]
  (.force 10 [(10,false,100000),(5,true,100001)]
  (.force 11 [(11,false,100000),(5,true,100001)]
  (.force 12 [(12,false,100000),(5,true,100001)]
  (.force 16 [(16,false,100000),(5,true,100001)]
  (.force 17 [(17,false,100000),(5,true,100001)]
  .done)))))))))))
  (.split 1
  (.force 0 [(0,false,100000),(1,true,100001)]
  (.force 2 [(2,false,100000),(1,true,100001)]
  (.force 3 [(3,false,100000),(1,true,100001)]
  (.force 4 [(4,false,100000),(1,true,100001)]
  (.force 6 [(6,false,100000),(1,true,100001)]
  (.force 7 [(7,false,100000),(1,true,100001)]
  (.force 8 [(8,false,100000),(1,true,100001)]
  (.force 9 [(9,false,100000),(1,true,100001)]
  (.force 10 [(10,false,100000),(1,true,100001)]
  (.force 11 [(11,false,100000),(1,true,100001)]
  .done))))))))))
  (.split 14
  (.force 0 [(0,false,100000),(14,true,100001)]
  (.force 2 [(2,false,100000),(14,true,100001)]
  (.force 3 [(3,false,100000),(14,true,100001)]
  (.force 4 [(4,false,100000),(14,true,100001)]
  (.force 6 [(6,false,100000),(14,true,100001)]
  (.force 7 [(7,false,100000),(14,true,100001)]
  (.force 8 [(8,false,100000),(14,true,100001)]
  (.force 9 [(9,false,100000),(14,true,100001)]
  (.force 10 [(10,false,100000),(14,true,100001)]
  .done)))))))))
  (.split 31
  (.force 0 [(31,false,100000),(0,true,100001)]
  (.force 2 [(31,false,100000),(2,true,100001)]
  (.force 3 [(31,false,100000),(3,true,100001)]
  (.force 4 [(31,false,100000),(4,true,100001)]
  (.force 8 [(31,false,100000),(8,true,100001)]
  (.force 9 [(31,false,100000),(9,true,100001)]
  (.force 10 [(31,false,100000),(10,true,100001)]
  (.force 11 [(31,false,100000),(11,true,100001)]
  .done))))))))
  (.split 15
  (.force 0 [(15,false,100000),(0,true,100001)]
  (.force 2 [(15,false,100000),(2,true,100001)]
  (.force 3 [(15,false,100000),(3,true,100001)]
  (.force 4 [(15,false,100000),(4,true,100001)]
  (.force 7 [(15,false,100000),(7,true,100001)]
  (.force 8 [(15,false,100000),(8,true,100001)]
  (.force 9 [(15,false,100000),(9,true,100001)]
  .done)))))))
  (.split 20
  (.force 2 [(2,false,100000),(20,true,100001)]
  (.force 8 [(8,false,100000),(20,true,100001)]
  (.force 9 [(9,false,100000),(20,true,100001)]
  (.force 16 [(16,false,100000),(20,true,100001)]
  (.force 18 [(18,false,100000),(20,true,100001)]
  (.force 23 [(23,false,100000),(20,true,100001)]
  .done))))))
  (.split 6
  (.force 0 [(6,false,100000),(0,true,100001)]
  (.force 3 [(6,false,100000),(3,true,100001)]
  (.force 4 [(6,false,100000),(4,true,100001)]
  (.force 7 [(6,false,100000),(7,true,100001)]
  (.force 10 [(6,false,100000),(10,true,100001)]
  .done)))))
  (.split 25
  (.force 4 [(25,false,100000),(4,true,100001)]
  (.force 10 [(25,false,100000),(10,true,100001)]
  (.force 12 [(25,false,100000),(12,true,100001)]
  (.force 16 [(25,false,100000),(16,true,100001)]
  .done))))
  (.split 7
  (.force 2 [(2,false,100000),(7,true,100001)]
  (.force 8 [(8,false,100000),(7,true,100001)]
  (.force 23 [(23,false,100000),(7,true,100001)]
  .done)))
  (.split 29
  (.force 22 [(22,false,100000),(29,true,100001)]
  (.split 28
  (.force 27 [(27,false,48),(28,true,37),(29,true,15)]
  .done)
  .done))
  (.split 12
  (.force 2 [(2,false,100000),(12,true,100001)]
  .done)
  .done)))))))))))

theorem v19 : check (panel ⟨true,true,false,false,true⟩) [] t19 [] [] = true := by decide +kernel

def t20 : Tree :=
  (.split 19
  (.force 0 [(0,false,100000),(19,true,100001)]
  (.force 1 [(1,false,100000),(19,true,100001)]
  (.force 2 [(2,false,100000),(19,true,100001)]
  (.force 3 [(3,false,100000),(19,true,100001)]
  (.force 4 [(4,false,100000),(19,true,100001)]
  (.force 6 [(6,false,100000),(19,true,100001)]
  (.force 7 [(7,false,100000),(19,true,100001)]
  (.force 8 [(8,false,100000),(19,true,100001)]
  (.force 9 [(9,false,100000),(19,true,100001)]
  (.force 10 [(10,false,100000),(19,true,100001)]
  (.force 11 [(11,false,100000),(19,true,100001)]
  .done)))))))))))
  (.split 31
  (.force 1 [(31,false,100000),(1,true,100001)]
  (.force 3 [(31,false,100000),(3,true,100001)]
  (.force 4 [(31,false,100000),(4,true,100001)]
  (.force 5 [(31,false,100000),(5,true,100001)]
  (.force 6 [(31,false,100000),(6,true,100001)]
  (.force 10 [(31,false,100000),(10,true,100001)]
  (.force 13 [(31,false,100000),(13,true,100001)]
  (.force 20 [(31,false,100000),(20,true,100001)]
  (.force 21 [(31,false,100000),(21,true,100001)]
  (.force 26 [(31,false,100000),(26,true,100001)]
  .done))))))))))
  (.split 17
  (.force 0 [(0,false,100000),(17,true,100001)]
  (.force 2 [(2,false,100000),(17,true,100001)]
  (.force 3 [(3,false,100000),(17,true,100001)]
  (.force 4 [(4,false,100000),(17,true,100001)]
  (.force 6 [(6,false,100000),(17,true,100001)]
  (.force 7 [(7,false,100000),(17,true,100001)]
  (.force 8 [(8,false,100000),(17,true,100001)]
  (.force 9 [(9,false,100000),(17,true,100001)]
  (.force 10 [(10,false,100000),(17,true,100001)]
  .done)))))))))
  (.split 12
  (.force 1 [(12,false,100000),(1,true,100001)]
  (.force 3 [(12,false,100000),(3,true,100001)]
  (.force 4 [(12,false,100000),(4,true,100001)]
  (.force 6 [(12,false,100000),(6,true,100001)]
  (.force 10 [(12,false,100000),(10,true,100001)]
  (.force 11 [(12,false,100000),(11,true,100001)]
  (.force 13 [(12,false,100000),(13,true,100001)]
  (.force 14 [(12,false,100000),(14,true,100001)]
  .done))))))))
  (.split 11
  (.force 3 [(3,false,100000),(11,true,100001)]
  (.force 4 [(4,false,100000),(11,true,100001)]
  (.force 6 [(6,false,100000),(11,true,100001)]
  (.force 7 [(7,false,100000),(11,true,100001)]
  (.force 10 [(10,false,100000),(11,true,100001)]
  (.force 14 [(11,false,100000),(14,true,100001)]
  (.force 15 [(11,false,100000),(15,true,100001)]
  .done)))))))
  (.split 0
  (.force 2 [(2,false,100000),(0,true,100001)]
  (.force 3 [(3,false,100000),(0,true,100001)]
  (.force 4 [(4,false,100000),(0,true,100001)]
  (.force 6 [(6,false,100000),(0,true,100001)]
  (.force 7 [(7,false,100000),(0,true,100001)]
  (.force 8 [(8,false,100000),(0,true,100001)]
  .done))))))
  (.split 5
  (.force 3 [(3,false,100000),(5,true,100001)]
  (.force 4 [(4,false,100000),(5,true,100001)]
  (.force 6 [(6,false,100000),(5,true,100001)]
  (.force 7 [(7,false,100000),(5,true,100001)]
  (.force 10 [(10,false,100000),(5,true,100001)]
  .done)))))
  (.split 14
  (.force 3 [(3,false,100000),(14,true,100001)]
  (.force 4 [(4,false,100000),(14,true,100001)]
  (.force 6 [(6,false,100000),(14,true,100001)]
  (.force 7 [(7,false,100000),(14,true,100001)]
  .done))))
  (.split 24
  (.force 3 [(3,false,100000),(24,true,100001)]
  (.force 4 [(4,false,100000),(24,true,100001)]
  (.force 6 [(6,false,100000),(24,true,100001)]
  .done)))
  (.split 15
  (.force 3 [(3,false,100000),(15,true,100001)]
  (.force 4 [(4,false,100000),(15,true,100001)]
  .done))
  (.split 25
  (.force 6 [(6,false,100000),(25,true,100001)]
  .done)
  .done)))))))))))

theorem v20 : check (panel ⟨false,false,true,false,true⟩) [] t20 [] [] = true := by decide +kernel

def t21 : Tree :=
  (.split 19
  (.force 0 [(0,false,100000),(19,true,100001)]
  (.force 2 [(2,false,100000),(19,true,100001)]
  (.force 3 [(3,false,100000),(19,true,100001)]
  (.force 4 [(4,false,100000),(19,true,100001)]
  (.force 6 [(6,false,100000),(19,true,100001)]
  (.force 7 [(7,false,100000),(19,true,100001)]
  (.force 8 [(8,false,100000),(19,true,100001)]
  (.force 9 [(9,false,100000),(19,true,100001)]
  (.force 10 [(10,false,100000),(19,true,100001)]
  (.force 11 [(11,false,100000),(19,true,100001)]
  (.force 12 [(12,false,100000),(19,true,100001)]
  .done)))))))))))
  (.split 31
  (.force 0 [(31,false,100000),(0,true,100001)]
  (.force 1 [(31,false,100000),(1,true,100001)]
  (.force 2 [(31,false,100000),(2,true,100001)]
  (.force 3 [(31,false,100000),(3,true,100001)]
  (.force 4 [(31,false,100000),(4,true,100001)]
  (.force 5 [(31,false,100000),(5,true,100001)]
  (.force 6 [(31,false,100000),(6,true,100001)]
  (.force 8 [(31,false,100000),(8,true,100001)]
  (.force 9 [(31,false,100000),(9,true,100001)]
  (.force 10 [(31,false,100000),(10,true,100001)]
  .done))))))))))
  (.split 11
  (.force 0 [(0,false,100000),(11,true,100001)]
  (.force 2 [(2,false,100000),(11,true,100001)]
  (.force 3 [(3,false,100000),(11,true,100001)]
  (.force 4 [(4,false,100000),(11,true,100001)]
  (.force 6 [(6,false,100000),(11,true,100001)]
  (.force 7 [(7,false,100000),(11,true,100001)]
  (.force 8 [(8,false,100000),(11,true,100001)]
  (.force 9 [(9,false,100000),(11,true,100001)]
  (.force 10 [(10,false,100000),(11,true,100001)]
  .done)))))))))
  (.split 12
  (.force 0 [(12,false,100000),(0,true,100001)]
  (.force 1 [(12,false,100000),(1,true,100001)]
  (.force 2 [(12,false,100000),(2,true,100001)]
  (.force 3 [(12,false,100000),(3,true,100001)]
  (.force 4 [(12,false,100000),(4,true,100001)]
  (.force 6 [(12,false,100000),(6,true,100001)]
  (.force 8 [(12,false,100000),(8,true,100001)]
  (.force 9 [(12,false,100000),(9,true,100001)]
  .done))))))))
  (.split 5
  (.force 0 [(0,false,100000),(5,true,100001)]
  (.force 2 [(2,false,100000),(5,true,100001)]
  (.force 3 [(3,false,100000),(5,true,100001)]
  (.force 4 [(4,false,100000),(5,true,100001)]
  (.force 6 [(6,false,100000),(5,true,100001)]
  (.force 7 [(7,false,100000),(5,true,100001)]
  (.force 8 [(8,false,100000),(5,true,100001)]
  .done)))))))
  (.split 14
  (.force 0 [(0,false,100000),(14,true,100001)]
  (.force 2 [(2,false,100000),(14,true,100001)]
  (.force 3 [(3,false,100000),(14,true,100001)]
  (.force 4 [(4,false,100000),(14,true,100001)]
  (.force 6 [(6,false,100000),(14,true,100001)]
  (.force 7 [(7,false,100000),(14,true,100001)]
  .done))))))
  (.split 24
  (.force 0 [(0,false,100000),(24,true,100001)]
  (.force 2 [(2,false,100000),(24,true,100001)]
  (.force 3 [(3,false,100000),(24,true,100001)]
  (.force 4 [(4,false,100000),(24,true,100001)]
  (.force 6 [(6,false,100000),(24,true,100001)]
  .done)))))
  (.split 15
  (.force 0 [(0,false,100000),(15,true,100001)]
  (.force 2 [(2,false,100000),(15,true,100001)]
  (.force 3 [(3,false,100000),(15,true,100001)]
  (.force 4 [(4,false,100000),(15,true,100001)]
  .done))))
  (.split 25
  (.force 2 [(2,false,100000),(25,true,100001)]
  (.force 6 [(6,false,100000),(25,true,100001)]
  (.force 7 [(7,false,100000),(25,true,100001)]
  .done)))
  (.split 20
  (.force 2 [(2,false,100000),(20,true,100001)]
  (.force 7 [(7,false,100000),(20,true,100001)]
  .done))
  (.split 1
  (.force 2 [(2,false,100000),(1,true,100001)]
  .done)
  .done)))))))))))

theorem v21 : check (panel ⟨true,false,true,false,true⟩) [] t21 [] [] = true := by decide +kernel

def t22 : Tree :=
  (.split 19
  (.force 0 [(0,false,100000),(19,true,100001)]
  (.force 2 [(2,false,100000),(19,true,100001)]
  (.force 3 [(3,false,100000),(19,true,100001)]
  (.force 4 [(4,false,100000),(19,true,100001)]
  (.force 8 [(8,false,100000),(19,true,100001)]
  (.force 9 [(9,false,100000),(19,true,100001)]
  (.force 10 [(10,false,100000),(19,true,100001)]
  (.force 11 [(11,false,100000),(19,true,100001)]
  (.force 12 [(12,false,100000),(19,true,100001)]
  (.force 16 [(16,false,100000),(19,true,100001)]
  (.force 17 [(17,false,100000),(19,true,100001)]
  .done)))))))))))
  (.split 1
  (.force 3 [(3,false,100000),(1,true,100001)]
  (.force 4 [(4,false,100000),(1,true,100001)]
  (.force 6 [(6,false,100000),(1,true,100001)]
  (.force 7 [(7,false,100000),(1,true,100001)]
  (.force 10 [(10,false,100000),(1,true,100001)]
  (.force 13 [(13,false,100000),(1,true,100001)]
  (.force 20 [(20,false,100000),(1,true,100001)]
  (.force 21 [(21,false,100000),(1,true,100001)]
  (.force 26 [(26,false,100000),(1,true,100001)]
  (.force 27 [(27,false,100000),(1,true,100001)]
  .done))))))))))
  (.split 14
  (.force 3 [(3,false,100000),(14,true,100001)]
  (.force 4 [(4,false,100000),(14,true,100001)]
  (.force 6 [(6,false,100000),(14,true,100001)]
  (.force 7 [(7,false,100000),(14,true,100001)]
  (.force 10 [(10,false,100000),(14,true,100001)]
  (.force 11 [(11,false,100000),(14,true,100001)]
  (.force 12 [(12,false,100000),(14,true,100001)]
  (.force 13 [(13,false,100000),(14,true,100001)]
  (.force 15 [(15,false,100000),(14,true,100001)]
  .done)))))))))
  (.split 17
  (.force 0 [(0,false,100000),(17,true,100001)]
  (.force 2 [(2,false,100000),(17,true,100001)]
  (.force 3 [(3,false,100000),(17,true,100001)]
  (.force 4 [(4,false,100000),(17,true,100001)]
  (.force 8 [(8,false,100000),(17,true,100001)]
  (.force 9 [(9,false,100000),(17,true,100001)]
  (.force 10 [(10,false,100000),(17,true,100001)]
  (.force 16 [(16,false,100000),(17,true,100001)]
  .done))))))))
  (.split 5
  (.force 3 [(3,false,100000),(5,true,100001)]
  (.force 4 [(4,false,100000),(5,true,100001)]
  (.force 10 [(10,false,100000),(5,true,100001)]
  (.force 20 [(20,false,100000),(5,true,100001)]
  (.force 21 [(21,false,100000),(5,true,100001)]
  (.force 22 [(22,false,100000),(5,true,100001)]
  (.force 26 [(26,false,100000),(5,true,100001)]
  .done)))))))
  (.split 24
  (.force 3 [(3,false,100000),(24,true,100001)]
  (.force 4 [(4,false,100000),(24,true,100001)]
  (.force 10 [(10,false,100000),(24,true,100001)]
  (.force 11 [(11,false,100000),(24,true,100001)]
  (.force 12 [(12,false,100000),(24,true,100001)]
  (.force 20 [(20,false,100000),(24,true,100001)]
  .done))))))
  (.split 31
  (.force 3 [(31,false,100000),(3,true,100001)]
  (.force 4 [(31,false,100000),(4,true,100001)]
  (.force 10 [(31,false,100000),(10,true,100001)]
  (.force 20 [(31,false,100000),(20,true,100001)]
  (.force 21 [(31,false,100000),(21,true,100001)]
  .done)))))
  (.split 15
  (.force 3 [(3,false,100000),(15,true,100001)]
  (.force 4 [(4,false,100000),(15,true,100001)]
  (.force 6 [(6,false,100000),(15,true,100001)]
  (.force 7 [(7,false,100000),(15,true,100001)]
  .done))))
  (.split 11
  (.force 3 [(3,false,100000),(11,true,100001)]
  (.force 4 [(4,false,100000),(11,true,100001)]
  (.force 10 [(10,false,100000),(11,true,100001)]
  .done)))
  (.split 0
  (.force 2 [(2,false,100000),(0,true,100001)]
  (.force 3 [(3,false,100000),(0,true,100001)]
  .done))
  (.split 12
  (.force 3 [(12,false,100000),(3,true,100001)]
  .done)
  .done)))))))))))

theorem v22 : check (panel ⟨false,true,true,false,true⟩) [] t22 [] [] = true := by decide +kernel

def t23 : Tree :=
  (.split 14
  (.force 0 [(0,false,100000),(14,true,100001)]
  (.force 2 [(2,false,100000),(14,true,100001)]
  (.force 3 [(3,false,100000),(14,true,100001)]
  (.force 4 [(4,false,100000),(14,true,100001)]
  (.force 6 [(6,false,100000),(14,true,100001)]
  (.force 7 [(7,false,100000),(14,true,100001)]
  (.force 8 [(8,false,100000),(14,true,100001)]
  (.force 9 [(9,false,100000),(14,true,100001)]
  (.force 10 [(10,false,100000),(14,true,100001)]
  (.force 11 [(11,false,100000),(14,true,100001)]
  (.force 12 [(12,false,100000),(14,true,100001)]
  .done)))))))))))
  (.split 19
  (.force 0 [(0,false,100000),(19,true,100001)]
  (.force 2 [(2,false,100000),(19,true,100001)]
  (.force 3 [(3,false,100000),(19,true,100001)]
  (.force 4 [(4,false,100000),(19,true,100001)]
  (.force 8 [(8,false,100000),(19,true,100001)]
  (.force 9 [(9,false,100000),(19,true,100001)]
  (.force 10 [(10,false,100000),(19,true,100001)]
  (.force 11 [(11,false,100000),(19,true,100001)]
  (.force 12 [(12,false,100000),(19,true,100001)]
  (.force 16 [(16,false,100000),(19,true,100001)]
  .done))))))))))
  (.split 1
  (.force 0 [(0,false,100000),(1,true,100001)]
  (.force 2 [(2,false,100000),(1,true,100001)]
  (.force 3 [(3,false,100000),(1,true,100001)]
  (.force 4 [(4,false,100000),(1,true,100001)]
  (.force 6 [(6,false,100000),(1,true,100001)]
  (.force 7 [(7,false,100000),(1,true,100001)]
  (.force 8 [(8,false,100000),(1,true,100001)]
  (.force 9 [(9,false,100000),(1,true,100001)]
  (.force 10 [(10,false,100000),(1,true,100001)]
  .done)))))))))
  (.split 5
  (.force 0 [(0,false,100000),(5,true,100001)]
  (.force 2 [(2,false,100000),(5,true,100001)]
  (.force 3 [(3,false,100000),(5,true,100001)]
  (.force 4 [(4,false,100000),(5,true,100001)]
  (.force 8 [(8,false,100000),(5,true,100001)]
  (.force 9 [(9,false,100000),(5,true,100001)]
  (.force 10 [(10,false,100000),(5,true,100001)]
  (.force 16 [(16,false,100000),(5,true,100001)]
  .done))))))))
  (.split 24
  (.force 0 [(0,false,100000),(24,true,100001)]
  (.force 2 [(2,false,100000),(24,true,100001)]
  (.force 3 [(3,false,100000),(24,true,100001)]
  (.force 4 [(4,false,100000),(24,true,100001)]
  (.force 8 [(8,false,100000),(24,true,100001)]
  (.force 9 [(9,false,100000),(24,true,100001)]
  (.force 10 [(10,false,100000),(24,true,100001)]
  .done)))))))
  (.split 31
  (.force 0 [(31,false,100000),(0,true,100001)]
  (.force 2 [(31,false,100000),(2,true,100001)]
  (.force 3 [(31,false,100000),(3,true,100001)]
  (.force 4 [(31,false,100000),(4,true,100001)]
  (.force 8 [(31,false,100000),(8,true,100001)]
  (.force 9 [(31,false,100000),(9,true,100001)]
  .done))))))
  (.split 15
  (.force 0 [(0,false,100000),(15,true,100001)]
  (.force 2 [(2,false,100000),(15,true,100001)]
  (.force 3 [(3,false,100000),(15,true,100001)]
  (.force 4 [(4,false,100000),(15,true,100001)]
  (.force 6 [(6,false,100000),(15,true,100001)]
  .done)))))
  (.split 11
  (.force 0 [(0,false,100000),(11,true,100001)]
  (.force 2 [(2,false,100000),(11,true,100001)]
  (.force 3 [(3,false,100000),(11,true,100001)]
  (.force 4 [(4,false,100000),(11,true,100001)]
  .done))))
  (.split 12
  (.force 0 [(12,false,100000),(0,true,100001)]
  (.force 2 [(12,false,100000),(2,true,100001)]
  (.force 3 [(12,false,100000),(3,true,100001)]
  .done)))
  (.split 25
  (.force 2 [(2,false,100000),(25,true,100001)]
  (.force 8 [(8,false,100000),(25,true,100001)]
  .done))
  (.split 20
  (.force 2 [(2,false,100000),(20,true,100001)]
  .done)
  .done)))))))))))

theorem v23 : check (panel ⟨true,true,true,false,true⟩) [] t23 [] [] = true := by decide +kernel

def t24 : Tree :=
  (.split 19
  (.force 0 [(0,false,100000),(19,true,100001)]
  (.force 2 [(2,false,100000),(19,true,100001)]
  (.force 3 [(3,false,100000),(19,true,100001)]
  (.force 4 [(4,false,100000),(19,true,100001)]
  (.force 6 [(6,false,100000),(19,true,100001)]
  (.force 7 [(7,false,100000),(19,true,100001)]
  (.force 8 [(8,false,100000),(19,true,100001)]
  (.force 9 [(9,false,100000),(19,true,100001)]
  (.force 10 [(10,false,100000),(19,true,100001)]
  (.force 11 [(11,false,100000),(19,true,100001)]
  (.force 12 [(12,false,100000),(19,true,100001)]
  .done)))))))))))
  (.split 29
  (.force 3 [(3,false,100000),(29,true,100001)]
  (.force 4 [(4,false,100000),(29,true,100001)]
  (.force 6 [(6,false,100000),(29,true,100001)]
  (.force 7 [(7,false,100000),(29,true,100001)]
  (.force 10 [(10,false,100000),(29,true,100001)]
  (.force 11 [(11,false,100000),(29,true,100001)]
  (.force 12 [(12,false,100000),(29,true,100001)]
  (.force 13 [(13,false,100000),(29,true,100001)]
  (.force 14 [(14,false,100000),(29,true,100001)]
  (.force 15 [(15,false,100000),(29,true,100001)]
  .done))))))))))
  (.split 17
  (.force 0 [(0,false,100000),(17,true,100001)]
  (.force 2 [(2,false,100000),(17,true,100001)]
  (.force 3 [(3,false,100000),(17,true,100001)]
  (.force 4 [(4,false,100000),(17,true,100001)]
  (.force 6 [(6,false,100000),(17,true,100001)]
  (.force 7 [(7,false,100000),(17,true,100001)]
  (.force 8 [(8,false,100000),(17,true,100001)]
  (.force 9 [(9,false,100000),(17,true,100001)]
  (.force 10 [(10,false,100000),(17,true,100001)]
  .done)))))))))
  (.split 5
  (.force 3 [(3,false,100000),(5,true,100001)]
  (.force 4 [(4,false,100000),(5,true,100001)]
  (.force 6 [(6,false,100000),(5,true,100001)]
  (.force 7 [(7,false,100000),(5,true,100001)]
  (.force 10 [(10,false,100000),(5,true,100001)]
  (.force 11 [(11,false,100000),(5,true,100001)]
  (.force 12 [(12,false,100000),(5,true,100001)]
  (.force 13 [(13,false,100000),(5,true,100001)]
  .done))))))))
  (.split 31
  (.force 1 [(31,false,100000),(1,true,100001)]
  (.force 3 [(31,false,100000),(3,true,100001)]
  (.force 4 [(31,false,100000),(4,true,100001)]
  (.force 6 [(31,false,100000),(6,true,100001)]
  (.force 10 [(31,false,100000),(10,true,100001)]
  (.force 11 [(31,false,100000),(11,true,100001)]
  (.force 12 [(31,false,100000),(12,true,100001)]
  .done)))))))
  (.split 27
  (.force 1 [(27,false,100000),(1,true,100001)]
  (.force 3 [(27,false,100000),(3,true,100001)]
  (.force 4 [(27,false,100000),(4,true,100001)]
  (.force 6 [(27,false,100000),(6,true,100001)]
  (.force 10 [(27,false,100000),(10,true,100001)]
  (.force 11 [(27,false,100000),(11,true,100001)]
  .done))))))
  (.split 0
  (.force 2 [(2,false,100000),(0,true,100001)]
  (.force 3 [(3,false,100000),(0,true,100001)]
  (.force 4 [(4,false,100000),(0,true,100001)]
  (.force 6 [(6,false,100000),(0,true,100001)]
  (.force 7 [(7,false,100000),(0,true,100001)]
  .done)))))
  (.split 28
  (.force 3 [(3,false,100000),(28,true,100001)]
  (.force 4 [(4,false,100000),(28,true,100001)]
  (.force 6 [(6,false,100000),(28,true,100001)]
  (.force 7 [(7,false,100000),(28,true,100001)]
  .done))))
  (.split 2
  (.force 7 [(7,false,100000),(2,true,100001)]
  (.force 8 [(8,false,100000),(2,true,100001)]
  (.force 9 [(9,false,100000),(2,true,100001)]
  .done)))
  (.split 20
  (.force 7 [(7,false,100000),(20,true,100001)]
  (.force 23 [(23,false,100000),(20,true,100001)]
  .done))
  (.split 1
  (.force 7 [(7,false,100000),(1,true,100001)]
  .done)
  .done)))))))))))

theorem v24 : check (panel ⟨false,false,false,true,true⟩) [] t24 [] [] = true := by decide +kernel

def t25 : Tree :=
  (.split 29
  (.force 0 [(0,false,100000),(29,true,100001)]
  (.force 2 [(2,false,100000),(29,true,100001)]
  (.force 3 [(3,false,100000),(29,true,100001)]
  (.force 4 [(4,false,100000),(29,true,100001)]
  (.force 6 [(6,false,100000),(29,true,100001)]
  (.force 7 [(7,false,100000),(29,true,100001)]
  (.force 8 [(8,false,100000),(29,true,100001)]
  (.force 9 [(9,false,100000),(29,true,100001)]
  (.force 10 [(10,false,100000),(29,true,100001)]
  (.force 11 [(11,false,100000),(29,true,100001)]
  (.force 12 [(12,false,100000),(29,true,100001)]
  .done)))))))))))
  (.split 5
  (.force 0 [(0,false,100000),(5,true,100001)]
  (.force 2 [(2,false,100000),(5,true,100001)]
  (.force 3 [(3,false,100000),(5,true,100001)]
  (.force 4 [(4,false,100000),(5,true,100001)]
  (.force 6 [(6,false,100000),(5,true,100001)]
  (.force 7 [(7,false,100000),(5,true,100001)]
  (.force 8 [(8,false,100000),(5,true,100001)]
  (.force 9 [(9,false,100000),(5,true,100001)]
  (.force 10 [(10,false,100000),(5,true,100001)]
  (.force 11 [(11,false,100000),(5,true,100001)]
  .done))))))))))
  (.split 31
  (.force 0 [(31,false,100000),(0,true,100001)]
  (.force 1 [(31,false,100000),(1,true,100001)]
  (.force 2 [(31,false,100000),(2,true,100001)]
  (.force 3 [(31,false,100000),(3,true,100001)]
  (.force 4 [(31,false,100000),(4,true,100001)]
  (.force 6 [(31,false,100000),(6,true,100001)]
  (.force 8 [(31,false,100000),(8,true,100001)]
  (.force 9 [(31,false,100000),(9,true,100001)]
  (.force 10 [(31,false,100000),(10,true,100001)]
  .done)))))))))
  (.split 27
  (.force 0 [(27,false,100000),(0,true,100001)]
  (.force 1 [(27,false,100000),(1,true,100001)]
  (.force 2 [(27,false,100000),(2,true,100001)]
  (.force 3 [(27,false,100000),(3,true,100001)]
  (.force 4 [(27,false,100000),(4,true,100001)]
  (.force 6 [(27,false,100000),(6,true,100001)]
  (.force 8 [(27,false,100000),(8,true,100001)]
  (.force 9 [(27,false,100000),(9,true,100001)]
  .done))))))))
  (.split 28
  (.force 2 [(2,false,100000),(28,true,100001)]
  (.force 3 [(3,false,100000),(28,true,100001)]
  (.force 4 [(4,false,100000),(28,true,100001)]
  (.force 6 [(6,false,100000),(28,true,100001)]
  (.force 7 [(7,false,100000),(28,true,100001)]
  (.force 8 [(8,false,100000),(28,true,100001)]
  (.force 9 [(9,false,100000),(28,true,100001)]
  .done)))))))
  (.split 20
  (.force 2 [(2,false,100000),(20,true,100001)]
  (.force 7 [(7,false,100000),(20,true,100001)]
  (.force 8 [(8,false,100000),(20,true,100001)]
  (.force 9 [(9,false,100000),(20,true,100001)]
  (.force 16 [(16,false,100000),(20,true,100001)]
  (.force 18 [(18,false,100000),(20,true,100001)]
  .done))))))
  (.split 1
  (.force 2 [(2,false,100000),(1,true,100001)]
  (.force 7 [(7,false,100000),(1,true,100001)]
  (.force 8 [(8,false,100000),(1,true,100001)]
  (.force 9 [(9,false,100000),(1,true,100001)]
  (.force 19 [(19,false,100000),(1,true,100001)]
  .done)))))
  (.split 26
  (.force 2 [(2,false,100000),(26,true,100001)]
  (.force 7 [(7,false,100000),(26,true,100001)]
  (.force 21 [(21,false,100000),(26,true,100001)]
  (.force 23 [(23,false,100000),(26,true,100001)]
  .done))))
  (.split 25
  (.force 12 [(25,false,100000),(12,true,100001)]
  (.force 13 [(25,false,100000),(13,true,100001)]
  (.force 24 [(25,false,100000),(24,true,100001)]
  .done)))
  (.split 2
  (.force 12 [(2,false,100000),(12,true,100001)]
  (.force 15 [(2,false,100000),(15,true,100001)]
  .done))
  (.split 13
  (.force 23 [(23,false,100000),(13,true,100001)]
  .done)
  .done)))))))))))

theorem v25 : check (panel ⟨true,false,false,true,true⟩) [] t25 [] [] = true := by decide +kernel

def t26 : Tree :=
  (.split 1
  (.force 3 [(3,false,100000),(1,true,100001)]
  (.force 4 [(4,false,100000),(1,true,100001)]
  (.force 6 [(6,false,100000),(1,true,100001)]
  (.force 7 [(7,false,100000),(1,true,100001)]
  (.force 10 [(10,false,100000),(1,true,100001)]
  (.force 11 [(11,false,100000),(1,true,100001)]
  (.force 12 [(12,false,100000),(1,true,100001)]
  (.force 13 [(13,false,100000),(1,true,100001)]
  (.force 14 [(14,false,100000),(1,true,100001)]
  (.force 15 [(15,false,100000),(1,true,100001)]
  (.force 20 [(20,false,100000),(1,true,100001)]
  .done)))))))))))
  (.split 19
  (.force 0 [(0,false,100000),(19,true,100001)]
  (.force 2 [(2,false,100000),(19,true,100001)]
  (.force 3 [(3,false,100000),(19,true,100001)]
  (.force 4 [(4,false,100000),(19,true,100001)]
  (.force 8 [(8,false,100000),(19,true,100001)]
  (.force 9 [(9,false,100000),(19,true,100001)]
  (.force 10 [(10,false,100000),(19,true,100001)]
  (.force 11 [(11,false,100000),(19,true,100001)]
  (.force 12 [(12,false,100000),(19,true,100001)]
  (.force 16 [(16,false,100000),(19,true,100001)]
  .done))))))))))
  (.split 17
  (.force 0 [(0,false,100000),(17,true,100001)]
  (.force 2 [(2,false,100000),(17,true,100001)]
  (.force 3 [(3,false,100000),(17,true,100001)]
  (.force 4 [(4,false,100000),(17,true,100001)]
  (.force 8 [(8,false,100000),(17,true,100001)]
  (.force 9 [(9,false,100000),(17,true,100001)]
  (.force 10 [(10,false,100000),(17,true,100001)]
  (.force 11 [(11,false,100000),(17,true,100001)]
  (.force 12 [(12,false,100000),(17,true,100001)]
  .done)))))))))
  (.split 5
  (.force 3 [(3,false,100000),(5,true,100001)]
  (.force 4 [(4,false,100000),(5,true,100001)]
  (.force 10 [(10,false,100000),(5,true,100001)]
  (.force 11 [(11,false,100000),(5,true,100001)]
  (.force 12 [(12,false,100000),(5,true,100001)]
  (.force 20 [(20,false,100000),(5,true,100001)]
  (.force 21 [(21,false,100000),(5,true,100001)]
  (.force 22 [(22,false,100000),(5,true,100001)]
  .done))))))))
  (.split 29
  (.force 3 [(3,false,100000),(29,true,100001)]
  (.force 4 [(4,false,100000),(29,true,100001)]
  (.force 10 [(10,false,100000),(29,true,100001)]
  (.force 11 [(11,false,100000),(29,true,100001)]
  (.force 12 [(12,false,100000),(29,true,100001)]
  (.force 20 [(20,false,100000),(29,true,100001)]
  (.force 21 [(21,false,100000),(29,true,100001)]
  .done)))))))
  (.split 14
  (.force 3 [(3,false,100000),(14,true,100001)]
  (.force 4 [(4,false,100000),(14,true,100001)]
  (.force 6 [(6,false,100000),(14,true,100001)]
  (.force 7 [(7,false,100000),(14,true,100001)]
  (.force 10 [(10,false,100000),(14,true,100001)]
  (.force 11 [(11,false,100000),(14,true,100001)]
  .done))))))
  (.split 0
  (.force 2 [(2,false,100000),(0,true,100001)]
  (.force 3 [(3,false,100000),(0,true,100001)]
  (.force 4 [(4,false,100000),(0,true,100001)]
  (.force 8 [(8,false,100000),(0,true,100001)]
  (.force 9 [(9,false,100000),(0,true,100001)]
  .done)))))
  (.split 28
  (.force 3 [(3,false,100000),(28,true,100001)]
  (.force 4 [(4,false,100000),(28,true,100001)]
  (.force 10 [(10,false,100000),(28,true,100001)]
  (.force 11 [(11,false,100000),(28,true,100001)]
  .done))))
  (.split 31
  (.force 3 [(31,false,100000),(3,true,100001)]
  (.force 4 [(31,false,100000),(4,true,100001)]
  (.force 10 [(31,false,100000),(10,true,100001)]
  .done)))
  (.split 27
  (.force 3 [(27,false,100000),(3,true,100001)]
  (.force 4 [(27,false,100000),(4,true,100001)]
  .done))
  (.split 15
  (.force 3 [(15,false,100000),(3,true,100001)]
  .done)
  .done)))))))))))

theorem v26 : check (panel ⟨false,true,false,true,true⟩) [] t26 [] [] = true := by decide +kernel

def t27 : Tree :=
  (.split 1
  (.force 0 [(0,false,100000),(1,true,100001)]
  (.force 2 [(2,false,100000),(1,true,100001)]
  (.force 3 [(3,false,100000),(1,true,100001)]
  (.force 4 [(4,false,100000),(1,true,100001)]
  (.force 6 [(6,false,100000),(1,true,100001)]
  (.force 7 [(7,false,100000),(1,true,100001)]
  (.force 8 [(8,false,100000),(1,true,100001)]
  (.force 9 [(9,false,100000),(1,true,100001)]
  (.force 10 [(10,false,100000),(1,true,100001)]
  (.force 11 [(11,false,100000),(1,true,100001)]
  (.force 12 [(12,false,100000),(1,true,100001)]
  .done)))))))))))
  (.split 5
  (.force 0 [(0,false,100000),(5,true,100001)]
  (.force 2 [(2,false,100000),(5,true,100001)]
  (.force 3 [(3,false,100000),(5,true,100001)]
  (.force 4 [(4,false,100000),(5,true,100001)]
  (.force 8 [(8,false,100000),(5,true,100001)]
  (.force 9 [(9,false,100000),(5,true,100001)]
  (.force 10 [(10,false,100000),(5,true,100001)]
  (.force 11 [(11,false,100000),(5,true,100001)]
  (.force 12 [(12,false,100000),(5,true,100001)]
  (.force 16 [(16,false,100000),(5,true,100001)]
  .done))))))))))
  (.split 29
  (.force 0 [(0,false,100000),(29,true,100001)]
  (.force 2 [(2,false,100000),(29,true,100001)]
  (.force 3 [(3,false,100000),(29,true,100001)]
  (.force 4 [(4,false,100000),(29,true,100001)]
  (.force 8 [(8,false,100000),(29,true,100001)]
  (.force 9 [(9,false,100000),(29,true,100001)]
  (.force 10 [(10,false,100000),(29,true,100001)]
  (.force 11 [(11,false,100000),(29,true,100001)]
  (.force 12 [(12,false,100000),(29,true,100001)]
  .done)))))))))
  (.split 14
  (.force 0 [(0,false,100000),(14,true,100001)]
  (.force 2 [(2,false,100000),(14,true,100001)]
  (.force 3 [(3,false,100000),(14,true,100001)]
  (.force 4 [(4,false,100000),(14,true,100001)]
  (.force 6 [(6,false,100000),(14,true,100001)]
  (.force 7 [(7,false,100000),(14,true,100001)]
  (.force 8 [(8,false,100000),(14,true,100001)]
  (.force 9 [(9,false,100000),(14,true,100001)]
  .done))))))))
  (.split 28
  (.force 2 [(2,false,100000),(28,true,100001)]
  (.force 3 [(3,false,100000),(28,true,100001)]
  (.force 4 [(4,false,100000),(28,true,100001)]
  (.force 8 [(8,false,100000),(28,true,100001)]
  (.force 9 [(9,false,100000),(28,true,100001)]
  (.force 10 [(10,false,100000),(28,true,100001)]
  (.force 11 [(11,false,100000),(28,true,100001)]
  .done)))))))
  (.split 31
  (.force 0 [(31,false,100000),(0,true,100001)]
  (.force 2 [(31,false,100000),(2,true,100001)]
  (.force 3 [(31,false,100000),(3,true,100001)]
  (.force 4 [(31,false,100000),(4,true,100001)]
  (.force 8 [(31,false,100000),(8,true,100001)]
  (.force 9 [(31,false,100000),(9,true,100001)]
  .done))))))
  (.split 27
  (.force 0 [(27,false,100000),(0,true,100001)]
  (.force 2 [(27,false,100000),(2,true,100001)]
  (.force 3 [(27,false,100000),(3,true,100001)]
  (.force 4 [(27,false,100000),(4,true,100001)]
  (.force 8 [(27,false,100000),(8,true,100001)]
  .done)))))
  (.split 15
  (.force 0 [(15,false,100000),(0,true,100001)]
  (.force 2 [(15,false,100000),(2,true,100001)]
  (.force 3 [(15,false,100000),(3,true,100001)]
  (.force 4 [(15,false,100000),(4,true,100001)]
  .done))))
  (.split 6
  (.force 0 [(6,false,100000),(0,true,100001)]
  (.force 3 [(6,false,100000),(3,true,100001)]
  (.force 4 [(6,false,100000),(4,true,100001)]
  .done)))
  (.split 20
  (.force 2 [(2,false,100000),(20,true,100001)]
  (.force 8 [(8,false,100000),(20,true,100001)]
  .done))
  (.split 26
  (.force 2 [(2,false,100000),(26,true,100001)]
  .done)
  .done)))))))))))

theorem v27 : check (panel ⟨true,true,false,true,true⟩) [] t27 [] [] = true := by decide +kernel

def t28 : Tree :=
  (.split 19
  (.force 0 [(0,false,100000),(19,true,100001)]
  (.force 1 [(1,false,100000),(19,true,100001)]
  (.force 2 [(2,false,100000),(19,true,100001)]
  (.force 3 [(3,false,100000),(19,true,100001)]
  (.force 4 [(4,false,100000),(19,true,100001)]
  (.force 6 [(6,false,100000),(19,true,100001)]
  (.force 7 [(7,false,100000),(19,true,100001)]
  (.force 8 [(8,false,100000),(19,true,100001)]
  (.force 9 [(9,false,100000),(19,true,100001)]
  (.force 10 [(10,false,100000),(19,true,100001)]
  (.force 11 [(11,false,100000),(19,true,100001)]
  .done)))))))))))
  (.split 17
  (.force 0 [(0,false,100000),(17,true,100001)]
  (.force 2 [(2,false,100000),(17,true,100001)]
  (.force 3 [(3,false,100000),(17,true,100001)]
  (.force 4 [(4,false,100000),(17,true,100001)]
  (.force 6 [(6,false,100000),(17,true,100001)]
  (.force 7 [(7,false,100000),(17,true,100001)]
  (.force 8 [(8,false,100000),(17,true,100001)]
  (.force 9 [(9,false,100000),(17,true,100001)]
  (.force 10 [(10,false,100000),(17,true,100001)]
  (.force 13 [(13,false,100000),(17,true,100001)]
  .done))))))))))
  (.split 15
  (.force 3 [(3,false,100000),(15,true,100001)]
  (.force 4 [(4,false,100000),(15,true,100001)]
  (.force 6 [(6,false,100000),(15,true,100001)]
  (.force 7 [(7,false,100000),(15,true,100001)]
  (.force 10 [(10,false,100000),(15,true,100001)]
  (.force 11 [(11,false,100000),(15,true,100001)]
  (.force 12 [(12,false,100000),(15,true,100001)]
  (.force 13 [(13,false,100000),(15,true,100001)]
  (.force 20 [(20,false,100000),(15,true,100001)]
  .done)))))))))
  (.split 31
  (.force 1 [(31,false,100000),(1,true,100001)]
  (.force 3 [(31,false,100000),(3,true,100001)]
  (.force 4 [(31,false,100000),(4,true,100001)]
  (.force 5 [(31,false,100000),(5,true,100001)]
  (.force 6 [(31,false,100000),(6,true,100001)]
  (.force 10 [(31,false,100000),(10,true,100001)]
  (.force 13 [(31,false,100000),(13,true,100001)]
  (.force 20 [(31,false,100000),(20,true,100001)]
  .done))))))))
  (.split 29
  (.force 3 [(3,false,100000),(29,true,100001)]
  (.force 4 [(4,false,100000),(29,true,100001)]
  (.force 6 [(6,false,100000),(29,true,100001)]
  (.force 7 [(7,false,100000),(29,true,100001)]
  (.force 10 [(10,false,100000),(29,true,100001)]
  (.force 13 [(13,false,100000),(29,true,100001)]
  (.force 20 [(20,false,100000),(29,true,100001)]
  .done)))))))
  (.split 24
  (.force 3 [(3,false,100000),(24,true,100001)]
  (.force 4 [(4,false,100000),(24,true,100001)]
  (.force 6 [(6,false,100000),(24,true,100001)]
  (.force 7 [(7,false,100000),(24,true,100001)]
  (.force 10 [(10,false,100000),(24,true,100001)]
  (.force 11 [(11,false,100000),(24,true,100001)]
  .done))))))
  (.split 14
  (.force 3 [(3,false,100000),(14,true,100001)]
  (.force 4 [(4,false,100000),(14,true,100001)]
  (.force 6 [(6,false,100000),(14,true,100001)]
  (.force 7 [(7,false,100000),(14,true,100001)]
  (.force 10 [(10,false,100000),(14,true,100001)]
  .done)))))
  (.split 5
  (.force 3 [(3,false,100000),(5,true,100001)]
  (.force 4 [(4,false,100000),(5,true,100001)]
  (.force 6 [(6,false,100000),(5,true,100001)]
  (.force 7 [(7,false,100000),(5,true,100001)]
  .done))))
  (.split 27
  (.force 1 [(27,false,100000),(1,true,100001)]
  (.force 3 [(27,false,100000),(3,true,100001)]
  (.force 4 [(27,false,100000),(4,true,100001)]
  .done)))
  (.split 12
  (.force 1 [(12,false,100000),(1,true,100001)]
  (.force 3 [(12,false,100000),(3,true,100001)]
  .done))
  (.split 11
  (.force 3 [(3,false,100000),(11,true,100001)]
  .done)
  .done)))))))))))

theorem v28 : check (panel ⟨false,false,true,true,true⟩) [] t28 [] [] = true := by decide +kernel

def t29 : Tree :=
  (.split 19
  (.force 0 [(0,false,100000),(19,true,100001)]
  (.force 2 [(2,false,100000),(19,true,100001)]
  (.force 3 [(3,false,100000),(19,true,100001)]
  (.force 4 [(4,false,100000),(19,true,100001)]
  (.force 6 [(6,false,100000),(19,true,100001)]
  (.force 7 [(7,false,100000),(19,true,100001)]
  (.force 8 [(8,false,100000),(19,true,100001)]
  (.force 9 [(9,false,100000),(19,true,100001)]
  (.force 10 [(10,false,100000),(19,true,100001)]
  (.force 11 [(11,false,100000),(19,true,100001)]
  (.force 12 [(12,false,100000),(19,true,100001)]
  .done)))))))))))
  (.split 15
  (.force 0 [(0,false,100000),(15,true,100001)]
  (.force 2 [(2,false,100000),(15,true,100001)]
  (.force 3 [(3,false,100000),(15,true,100001)]
  (.force 4 [(4,false,100000),(15,true,100001)]
  (.force 6 [(6,false,100000),(15,true,100001)]
  (.force 7 [(7,false,100000),(15,true,100001)]
  (.force 8 [(8,false,100000),(15,true,100001)]
  (.force 9 [(9,false,100000),(15,true,100001)]
  (.force 10 [(10,false,100000),(15,true,100001)]
  (.force 11 [(11,false,100000),(15,true,100001)]
  .done))))))))))
  (.split 11
  (.force 0 [(0,false,100000),(11,true,100001)]
  (.force 2 [(2,false,100000),(11,true,100001)]
  (.force 3 [(3,false,100000),(11,true,100001)]
  (.force 4 [(4,false,100000),(11,true,100001)]
  (.force 6 [(6,false,100000),(11,true,100001)]
  (.force 7 [(7,false,100000),(11,true,100001)]
  (.force 8 [(8,false,100000),(11,true,100001)]
  (.force 9 [(9,false,100000),(11,true,100001)]
  (.force 10 [(10,false,100000),(11,true,100001)]
  .done)))))))))
  (.split 31
  (.force 0 [(31,false,100000),(0,true,100001)]
  (.force 1 [(31,false,100000),(1,true,100001)]
  (.force 2 [(31,false,100000),(2,true,100001)]
  (.force 3 [(31,false,100000),(3,true,100001)]
  (.force 4 [(31,false,100000),(4,true,100001)]
  (.force 5 [(31,false,100000),(5,true,100001)]
  (.force 6 [(31,false,100000),(6,true,100001)]
  (.force 8 [(31,false,100000),(8,true,100001)]
  .done))))))))
  (.split 29
  (.force 0 [(0,false,100000),(29,true,100001)]
  (.force 2 [(2,false,100000),(29,true,100001)]
  (.force 3 [(3,false,100000),(29,true,100001)]
  (.force 4 [(4,false,100000),(29,true,100001)]
  (.force 6 [(6,false,100000),(29,true,100001)]
  (.force 7 [(7,false,100000),(29,true,100001)]
  (.force 8 [(8,false,100000),(29,true,100001)]
  .done)))))))
  (.split 24
  (.force 0 [(0,false,100000),(24,true,100001)]
  (.force 2 [(2,false,100000),(24,true,100001)]
  (.force 3 [(3,false,100000),(24,true,100001)]
  (.force 4 [(4,false,100000),(24,true,100001)]
  (.force 6 [(6,false,100000),(24,true,100001)]
  (.force 7 [(7,false,100000),(24,true,100001)]
  .done))))))
  (.split 14
  (.force 0 [(0,false,100000),(14,true,100001)]
  (.force 2 [(2,false,100000),(14,true,100001)]
  (.force 3 [(3,false,100000),(14,true,100001)]
  (.force 4 [(4,false,100000),(14,true,100001)]
  (.force 6 [(6,false,100000),(14,true,100001)]
  .done)))))
  (.split 5
  (.force 0 [(0,false,100000),(5,true,100001)]
  (.force 2 [(2,false,100000),(5,true,100001)]
  (.force 3 [(3,false,100000),(5,true,100001)]
  (.force 4 [(4,false,100000),(5,true,100001)]
  .done))))
  (.split 28
  (.force 2 [(2,false,100000),(28,true,100001)]
  (.force 3 [(3,false,100000),(28,true,100001)]
  (.force 4 [(4,false,100000),(28,true,100001)]
  .done)))
  (.split 27
  (.force 0 [(27,false,100000),(0,true,100001)]
  (.force 1 [(27,false,100000),(1,true,100001)]
  .done))
  (.split 12
  (.force 0 [(12,false,100000),(0,true,100001)]
  .done)
  .done)))))))))))

theorem v29 : check (panel ⟨true,false,true,true,true⟩) [] t29 [] [] = true := by decide +kernel

def t30 : Tree :=
  (.split 19
  (.force 0 [(0,false,100000),(19,true,100001)]
  (.force 2 [(2,false,100000),(19,true,100001)]
  (.force 3 [(3,false,100000),(19,true,100001)]
  (.force 4 [(4,false,100000),(19,true,100001)]
  (.force 8 [(8,false,100000),(19,true,100001)]
  (.force 9 [(9,false,100000),(19,true,100001)]
  (.force 10 [(10,false,100000),(19,true,100001)]
  (.force 11 [(11,false,100000),(19,true,100001)]
  (.force 12 [(12,false,100000),(19,true,100001)]
  (.force 16 [(16,false,100000),(19,true,100001)]
  (.force 17 [(17,false,100000),(19,true,100001)]
  .done)))))))))))
  (.split 1
  (.force 3 [(3,false,100000),(1,true,100001)]
  (.force 4 [(4,false,100000),(1,true,100001)]
  (.force 6 [(6,false,100000),(1,true,100001)]
  (.force 7 [(7,false,100000),(1,true,100001)]
  (.force 10 [(10,false,100000),(1,true,100001)]
  (.force 13 [(13,false,100000),(1,true,100001)]
  (.force 20 [(20,false,100000),(1,true,100001)]
  (.force 21 [(21,false,100000),(1,true,100001)]
  (.force 26 [(26,false,100000),(1,true,100001)]
  (.force 27 [(27,false,100000),(1,true,100001)]
  .done))))))))))
  (.split 24
  (.force 3 [(3,false,100000),(24,true,100001)]
  (.force 4 [(4,false,100000),(24,true,100001)]
  (.force 10 [(10,false,100000),(24,true,100001)]
  (.force 11 [(11,false,100000),(24,true,100001)]
  (.force 12 [(12,false,100000),(24,true,100001)]
  (.force 20 [(20,false,100000),(24,true,100001)]
  (.force 21 [(21,false,100000),(24,true,100001)]
  (.force 23 [(23,false,100000),(24,true,100001)]
  (.force 6 [(6,false,100000),(24,true,100001)]
  .done)))))))))
  (.split 14
  (.force 3 [(3,false,100000),(14,true,100001)]
  (.force 4 [(4,false,100000),(14,true,100001)]
  (.force 6 [(6,false,100000),(14,true,100001)]
  (.force 7 [(7,false,100000),(14,true,100001)]
  (.force 10 [(10,false,100000),(14,true,100001)]
  (.force 11 [(11,false,100000),(14,true,100001)]
  (.force 12 [(12,false,100000),(14,true,100001)]
  (.force 13 [(13,false,100000),(14,true,100001)]
  .done))))))))
  (.split 29
  (.force 3 [(3,false,100000),(29,true,100001)]
  (.force 4 [(4,false,100000),(29,true,100001)]
  (.force 10 [(10,false,100000),(29,true,100001)]
  (.force 20 [(20,false,100000),(29,true,100001)]
  (.force 21 [(21,false,100000),(29,true,100001)]
  (.force 26 [(26,false,100000),(29,true,100001)]
  (.force 27 [(27,false,100000),(29,true,100001)]
  .done)))))))
  (.split 17
  (.force 0 [(0,false,100000),(17,true,100001)]
  (.force 2 [(2,false,100000),(17,true,100001)]
  (.force 3 [(3,false,100000),(17,true,100001)]
  (.force 4 [(4,false,100000),(17,true,100001)]
  (.force 8 [(8,false,100000),(17,true,100001)]
  (.force 9 [(9,false,100000),(17,true,100001)]
  .done))))))
  (.split 5
  (.force 3 [(3,false,100000),(5,true,100001)]
  (.force 4 [(4,false,100000),(5,true,100001)]
  (.force 10 [(10,false,100000),(5,true,100001)]
  (.force 20 [(20,false,100000),(5,true,100001)]
  (.force 21 [(21,false,100000),(5,true,100001)]
  .done)))))
  (.split 31
  (.force 3 [(31,false,100000),(3,true,100001)]
  (.force 4 [(31,false,100000),(4,true,100001)]
  (.force 10 [(31,false,100000),(10,true,100001)]
  (.force 20 [(31,false,100000),(20,true,100001)]
  .done))))
  (.split 27
  (.force 3 [(27,false,100000),(3,true,100001)]
  (.force 4 [(27,false,100000),(4,true,100001)]
  (.force 10 [(27,false,100000),(10,true,100001)]
  .done)))
  (.split 15
  (.force 3 [(3,false,100000),(15,true,100001)]
  (.force 4 [(4,false,100000),(15,true,100001)]
  .done))
  (.split 11
  (.force 3 [(3,false,100000),(11,true,100001)]
  .done)
  .done)))))))))))

theorem v30 : check (panel ⟨false,true,true,true,true⟩) [] t30 [] [] = true := by decide +kernel

def t31 : Tree :=
  (.split 1
  (.force 0 [(0,false,100000),(1,true,100001)]
  (.force 2 [(2,false,100000),(1,true,100001)]
  (.force 3 [(3,false,100000),(1,true,100001)]
  (.force 4 [(4,false,100000),(1,true,100001)]
  (.force 6 [(6,false,100000),(1,true,100001)]
  (.force 7 [(7,false,100000),(1,true,100001)]
  (.force 8 [(8,false,100000),(1,true,100001)]
  (.force 9 [(9,false,100000),(1,true,100001)]
  (.force 10 [(10,false,100000),(1,true,100001)]
  (.force 13 [(13,false,100000),(1,true,100001)]
  (.force 16 [(16,false,100000),(1,true,100001)]
  .done)))))))))))
  (.split 24
  (.force 0 [(0,false,100000),(24,true,100001)]
  (.force 2 [(2,false,100000),(24,true,100001)]
  (.force 3 [(3,false,100000),(24,true,100001)]
  (.force 4 [(4,false,100000),(24,true,100001)]
  (.force 8 [(8,false,100000),(24,true,100001)]
  (.force 9 [(9,false,100000),(24,true,100001)]
  (.force 10 [(10,false,100000),(24,true,100001)]
  (.force 11 [(11,false,100000),(24,true,100001)]
  (.force 12 [(12,false,100000),(24,true,100001)]
  (.force 16 [(16,false,100000),(24,true,100001)]
  .done))))))))))
  (.split 5
  (.force 0 [(0,false,100000),(5,true,100001)]
  (.force 2 [(2,false,100000),(5,true,100001)]
  (.force 3 [(3,false,100000),(5,true,100001)]
  (.force 4 [(4,false,100000),(5,true,100001)]
  (.force 8 [(8,false,100000),(5,true,100001)]
  (.force 9 [(9,false,100000),(5,true,100001)]
  (.force 10 [(10,false,100000),(5,true,100001)]
  (.force 16 [(16,false,100000),(5,true,100001)]
  (.force 17 [(17,false,100000),(5,true,100001)]
  .done)))))))))
  (.split 29
  (.force 0 [(0,false,100000),(29,true,100001)]
  (.force 2 [(2,false,100000),(29,true,100001)]
  (.force 3 [(3,false,100000),(29,true,100001)]
  (.force 4 [(4,false,100000),(29,true,100001)]
  (.force 8 [(8,false,100000),(29,true,100001)]
  (.force 9 [(9,false,100000),(29,true,100001)]
  (.force 10 [(10,false,100000),(29,true,100001)]
  (.force 16 [(16,false,100000),(29,true,100001)]
  .done))))))))
  (.split 19
  (.force 0 [(0,false,100000),(19,true,100001)]
  (.force 2 [(2,false,100000),(19,true,100001)]
  (.force 3 [(3,false,100000),(19,true,100001)]
  (.force 4 [(4,false,100000),(19,true,100001)]
  (.force 8 [(8,false,100000),(19,true,100001)]
  (.force 9 [(9,false,100000),(19,true,100001)]
  (.force 10 [(10,false,100000),(19,true,100001)]
  .done)))))))
  (.split 14
  (.force 0 [(0,false,100000),(14,true,100001)]
  (.force 2 [(2,false,100000),(14,true,100001)]
  (.force 3 [(3,false,100000),(14,true,100001)]
  (.force 4 [(4,false,100000),(14,true,100001)]
  (.force 6 [(6,false,100000),(14,true,100001)]
  (.force 7 [(7,false,100000),(14,true,100001)]
  .done))))))
  (.split 15
  (.force 0 [(0,false,100000),(15,true,100001)]
  (.force 2 [(2,false,100000),(15,true,100001)]
  (.force 3 [(3,false,100000),(15,true,100001)]
  (.force 4 [(4,false,100000),(15,true,100001)]
  (.force 6 [(6,false,100000),(15,true,100001)]
  .done)))))
  (.split 11
  (.force 0 [(0,false,100000),(11,true,100001)]
  (.force 2 [(2,false,100000),(11,true,100001)]
  (.force 3 [(3,false,100000),(11,true,100001)]
  (.force 4 [(4,false,100000),(11,true,100001)]
  .done))))
  (.split 28
  (.force 2 [(2,false,100000),(28,true,100001)]
  (.force 3 [(3,false,100000),(28,true,100001)]
  (.force 4 [(4,false,100000),(28,true,100001)]
  .done)))
  (.split 31
  (.force 0 [(31,false,100000),(0,true,100001)]
  (.force 2 [(31,false,100000),(2,true,100001)]
  .done))
  (.split 27
  (.force 0 [(27,false,100000),(0,true,100001)]
  .done)
  .done)))))))))))

theorem v31 : check (panel ⟨true,true,true,true,true⟩) [] t31 [] [] = true := by decide +kernel


/-- A fit with at most ten rejected bands uses precisely the reported
swap flags and one of the seven indicated rejection sets. -/
theorem maximal (s : Swaps) {w : Mass} (hw : Valid w)
    (h : (rejected (panel s) w).card ≤ 10) :
    (rejected (panel s) w).card = 10 ∧ s = optimum ∧
      ∃ a ∈ masks, a.toFinset = rejected (panel s) w := by
  rcases s with ⟨a,b,c,d,e⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e
  · obtain ⟨_,m,_⟩ := (certificate hw v0).2 h
    simp at m
  · obtain ⟨_,m,_⟩ := (certificate hw v16).2 h
    simp at m
  · obtain ⟨_,m,_⟩ := (certificate hw v8).2 h
    simp at m
  · obtain ⟨_,m,_⟩ := (certificate hw v24).2 h
    simp at m
  · obtain ⟨_,m,_⟩ := (certificate hw v4).2 h
    simp at m
  · obtain ⟨_,m,_⟩ := (certificate hw v20).2 h
    simp at m
  · obtain ⟨_,m,_⟩ := (certificate hw v12).2 h
    simp at m
  · obtain ⟨_,m,_⟩ := (certificate hw v28).2 h
    simp at m
  · obtain ⟨_,m,_⟩ := (certificate hw v2).2 h
    simp at m
  · obtain ⟨_,m,_⟩ := (certificate hw v18).2 h
    simp at m
  · obtain ⟨_,m,_⟩ := (certificate hw v10).2 h
    simp at m
  · obtain ⟨_,m,_⟩ := (certificate hw v26).2 h
    simp at m
  · obtain ⟨_,m,_⟩ := (certificate hw v6).2 h
    simp at m
  · obtain ⟨_,m,_⟩ := (certificate hw v22).2 h
    simp at m
  · obtain ⟨_,m,_⟩ := (certificate hw v14).2 h
    simp at m
  · obtain ⟨_,m,_⟩ := (certificate hw v30).2 h
    simp at m
  · have r := certificate hw v1
    exact ⟨le_antisymm h r.1,rfl,r.2 h⟩
  · obtain ⟨_,m,_⟩ := (certificate hw v17).2 h
    simp at m
  · obtain ⟨_,m,_⟩ := (certificate hw v9).2 h
    simp at m
  · obtain ⟨_,m,_⟩ := (certificate hw v25).2 h
    simp at m
  · obtain ⟨_,m,_⟩ := (certificate hw v5).2 h
    simp at m
  · obtain ⟨_,m,_⟩ := (certificate hw v21).2 h
    simp at m
  · obtain ⟨_,m,_⟩ := (certificate hw v13).2 h
    simp at m
  · obtain ⟨_,m,_⟩ := (certificate hw v29).2 h
    simp at m
  · obtain ⟨_,m,_⟩ := (certificate hw v3).2 h
    simp at m
  · obtain ⟨_,m,_⟩ := (certificate hw v19).2 h
    simp at m
  · obtain ⟨_,m,_⟩ := (certificate hw v11).2 h
    simp at m
  · obtain ⟨_,m,_⟩ := (certificate hw v27).2 h
    simp at m
  · obtain ⟨_,m,_⟩ := (certificate hw v7).2 h
    simp at m
  · obtain ⟨_,m,_⟩ := (certificate hw v23).2 h
    simp at m
  · obtain ⟨_,m,_⟩ := (certificate hw v15).2 h
    simp at m
  · obtain ⟨_,m,_⟩ := (certificate hw v31).2 h
    simp at m

theorem ceiling (s : Swaps) {w : Mass} (hw : Valid w) :
    10 ≤ (rejected (panel s) w).card := by
  rcases le_total (rejected (panel s) w).card 10 with h | h
  · exact (maximal s hw h).1.ge
  · exact h

assert_kernel_only maximal
assert_kernel_only ceiling
end TetraStereo.Engine.RingContactSurvey
