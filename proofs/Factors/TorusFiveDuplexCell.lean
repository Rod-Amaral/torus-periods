import TorusFiveDuplexDigit
namespace Torus.Duplex
open Digits

abbrev Cell := Fin 2 × Fin 3

def bit (u:Fin 3) : Fin 2 := if u=2 then 1 else 0
def digit (i:Cell) : ℕ := if i.1=0 then (bit i.2).val else if i.2=1 then 2 else 1

abbrev test (i j k:Cell) := i.1≠j.1 → bit i.2 = bit j.2 → bit i.2 = bit k.2

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8000 in
theorem tiny : ∀ i j k : Cell, i≠j → i≠k → j≠k →
    test i j k → test j k i → test k i j →
    ¬det3 i.2 j.2 k.2 (digit i) (digit j) (digit k) := by
  simp only [det3,test,Prod.forall]
  decide +kernel

theorem single : ∀ i j k:Fin 3, i≠j → i≠k → j≠k →
    ¬det3 i j k (bit i).val (bit j).val (bit k).val := by
  unfold det3
  decide +kernel

variable {a b:ℕ} {i j k:Cell}

def west (w:Fin 2 ↪ Fin (2^a)) (i:Cell) := pack 2 a i.1 (w (bit i.2)) 0
def east (e:Fin (3^b)) (i:Cell) := pack 3 b i.2 e (digit i)

theorem west_ok {w:Fin 2 ↪ Fin (2^a)}
    (L:Flat 2 (2^a:ℕ) (west w i) (west w j) (west w k)) :
    test i j k := by
  intro ne same
  apply w.injective
  unfold west at L
  rw [←same] at L
  exact code Nat.prime_two le_rfl L ne

theorem pair {w:Fin 2 ↪ Fin (2^a)} {e:Fin (3^b)}
    (L:Flat 2 (2^a:ℕ) (west w i) (west w j) (west w k))
    (M:Flat 3 (3^(b+1):ℕ) (east e i) (east e j) (east e k))
    (ij:i≠j) (ik:i≠k) (jk:j≠k) : False :=
  tiny i j k ij ik jk (west_ok L) (west_ok L.rotate) (west_ok L.rotate.rotate) (high M)

def alt (e:Fin 2 ↪ Fin (3^b)) (i:Cell) := pack 3 b i.2 (e i.1) (bit i.2).val

theorem diff {e:Fin 2 ↪ Fin (3^b)}
    (M:Flat 3 (3^(b+1):ℕ) (alt e i) (alt e j) (alt e k))
    (ij:i≠j) (ik:i≠k) (jk:j≠k) : i.1≠j.1 := by
  intro s
  have n : i.2≠j.2 := fun h => ij (Prod.ext s h)
  unfold alt at M
  rw [←s] at M
  have t := e.injective (code Nat.prime_three (Nat.le_succ _) M n)
  rw [←t] at M
  exact single _ _ _ n (fun h => ik (Prod.ext t h)) (fun h => jk (Prod.ext (s.symm.trans t) h))
    (high M)

theorem other {e:Fin 2 ↪ Fin (3^b)}
    (M:Flat 3 (3^(b+1):ℕ) (alt e i) (alt e j) (alt e k))
    (ij:i≠j) (ik:i≠k) (jk:j≠k) : False := by
  have x := diff M ij ik jk
  have y := diff M.rotate jk ij.symm ik.symm
  have z := diff M.rotate.rotate ik.symm jk.symm ij
  omega

#print axioms tiny
#print axioms pair
#print axioms other
end Torus.Duplex
