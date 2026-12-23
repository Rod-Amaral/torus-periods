import TorusFiveGridCert

namespace Torus.BinaryLift

def points : Array Point :=
  #[(0,0),(18,2952),(36,1440),(6,3240),(24,0),(42,1800),
    (12,1440),(30,936),(16,648),(34,1296),(4,2088),(22,2736),
    (40,1800),(10,1296),(28,936),(46,2736),(17,2052),(35,1548),
    (5,1188),(23,684),(41,2052),(11,1548),(29,1188),(47,684),
    (33,2946),(15,2442),(45,930),(27,2730),(9,2946),(39,1290),
    (21,930),(3,426),(1,138),(31,786),(13,1578),(43,2226),
    (25,1290),(7,786),(37,426),(19,2226),(32,1542),(14,1038),
    (44,678),(26,174),(8,1542),(38,1038),(20,678),(2,174),
    (0,1),(18,2953),(36,1441),(6,3241),(24,1),(42,1801),
    (12,1441),(30,937),(16,649),(34,1297),(4,2089),(22,2737),
    (40,1801),(10,1297),(28,937),(46,2737),(17,2053),(35,1549),
    (5,1189),(23,685),(41,2053),(11,1549),(29,1189),(47,685),
    (33,2947),(15,2443),(45,931),(27,2731),(9,2947),(39,1291),
    (21,931),(3,427),(1,139),(31,787),(13,1579),(43,2227),
    (25,1291),(7,787),(37,427),(19,2227),(32,1543),(14,1039),
    (44,679),(26,175),(8,1543),(38,1039),(20,679),(2,175)]

def checkAt (i : Fin 96) :=
  (List.finRange 96).all fun j => !decide (i < j) ||
    (List.finRange 96).all fun k => !decide (j < k) ||
      GridCert.clears 48 3456 (GridCert.pt points i) (GridCert.pt points j) (GridCert.pt points k)

def part (c : ℕ) := (List.finRange 8).all fun j =>
  checkAt ⟨(12*j.val+c)%96,Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 15000000

theorem run0 : part 0 = true := by decide +kernel
theorem run1 : part 1 = true := by decide +kernel
theorem run2 : part 2 = true := by decide +kernel
theorem run3 : part 3 = true := by decide +kernel
theorem run4 : part 4 = true := by decide +kernel
theorem run5 : part 5 = true := by decide +kernel
theorem run6 : part 6 = true := by decide +kernel
theorem run7 : part 7 = true := by decide +kernel
theorem run8 : part 8 = true := by decide +kernel
theorem run9 : part 9 = true := by decide +kernel
theorem run10 : part 10 = true := by decide +kernel
theorem run11 : part 11 = true := by decide +kernel

theorem tested (c : ℕ) (hc : c<12) : part c = true := by
  rcases (show c=0 ∨ c=1 ∨ c=2 ∨ c=3 ∨ c=4 ∨ c=5 ∨ c=6 ∨ c=7 ∨ c=8 ∨ c=9 ∨ c=10 ∨ c=11 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact run0
  · exact run1
  · exact run2
  · exact run3
  · exact run4
  · exact run5
  · exact run6
  · exact run7
  · exact run8
  · exact run9
  · exact run10
  · exact run11

theorem cap3456 : HasCap 48 3456 96 := by
  apply GridCert.cert (T:=points)
  apply List.all_eq_true.mpr
  intro i _
  let j : Fin 8 := ⟨i.val/12,by omega⟩
  have check := List.all_eq_true.mp (tested (i.val%12) (by omega)) j (List.mem_finRange _)
  have he : (⟨(12*j.val+i.val%12)%96,Nat.mod_lt _ (by decide)⟩ : Fin 96) = i := by
    apply Fin.ext
    dsimp [j]
    omega
  change checkAt _ = true at check
  rw [he] at check
  exact check

#print axioms cap3456
end Torus.BinaryLift
