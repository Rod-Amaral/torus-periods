import TorusFiveScaleUpper
namespace Torus.Distribution
open Finset
variable {N Y K D d m p q r n t:ℕ} {S T:Finset ℕ}

theorem square_room (d:ℕ) (pd:0<d) : 48*d*d≤32^(2*d) := by
  have g : d≤2^d := (Nat.lt_two_pow_self (n:=d)).le
  have h : 48≤2^(8*d) := le_trans (by decide : 48≤2^8)
    (Nat.pow_le_pow_right (by decide) (by omega))
  apply (Nat.mul_le_mul (Nat.mul_le_mul h g) g).trans
  rw [←pow_add,←pow_add,show 32=2^5 by decide,←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem distance (pd:1<D) (large:D≤d) :
    (12*(D+D^(32^(128*d)))+4)^(8*d) ≤ scaleTop (130*d) := by
  let t := 32^(128*d)
  let Y := D^t
  have db : D≤Y := Nat.le_pow (Nat.pow_pos (by decide))
  have g : 12*(D+Y)+4 ≤ Y^6 := by
    have e : 32≤Y^5 := Nat.pow_le_pow_left (by omega : 2≤Y) 5
    have m := Nat.mul_le_mul_right Y e
    rw [pow_succ Y 5]
    omega
  have lo : D ≤ 2^d := large.trans (Nat.lt_two_pow_self (n:=d)).le
  show (12*(D+Y)+4)^(8*d) ≤ _
  calc
    _ ≤ (Y^6)^(8*d) := Nat.pow_le_pow_left g _
    _ ≤ (((2^d)^t)^6)^(8*d) :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.pow_le_pow_left lo _) _) _
    _ = 2^(t*(48*d*d)) := by simp only [←pow_mul];congr 1;ring
    _ ≤ 2^(t*32^(2*d)) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (square_room d (by omega)))
    _ = _ := by unfold scaleTop t;rw [←pow_add,show 128*d+2*d=130*d by omega]

theorem power_ready (pd:1<D) (large:D≤d) (big:scaleTop (130*d)≤N) :
    D^2≤N ∧ D^(32^(128*d))≤N ∧
    (12*(D+D^(32^(128*d)))+4)^(8*d)≤N := by
  have g := (distance pd large).trans big
  have c := (Nat.le_pow (a:=12*(D+D^(32^(128*d)))+4) (by omega : 0<8*d)).trans g
  have l : D^(32^(128*d))≤N := by omega
  have e : D≤D^(32^(128*d)) := Nat.le_pow (by positivity)
  have f : D^2 ≤ (12*(D+D^(32^(128*d)))+4)^(8*d) :=
    (Nat.pow_le_pow_left (by omega : D≤12*(D+D^(32^(128*d)))+4) 2).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  exact ⟨f.trans g,l,g⟩

#print axioms power_ready
end Torus.Distribution
