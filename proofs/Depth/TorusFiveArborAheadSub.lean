import TorusFiveArborAheadPower
namespace Torus.Near
open ArcGap Finset Tall Average TangentProof
open scoped Classical
variable {p q a b k d m n r s j l : ℕ} [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "M" => ZMod m
local notation "Q" => ZMod (q^a)
variable {S:Finset (XY p)}
variable {V U:Finset I}

theorem Multi.submulti [NeZero q] [NeZero r] (h:Multi (r*q) (s*n) p d f)
    (C:(r*s).Coprime (q*n)) (z:ZMod r) :
    Multi q n p d (fun i:stripe f z => f i) := by
  have H := h.co.of_dvd (Nat.mul_dvd_mul (dvd_mul_left q r) (dvd_mul_left n s)) (dvd_refl _)
  refine ⟨H,h.odd,h.restrict C z,?_,h.enough⟩
  rw [Fintype.card_coe]
  have H:=h.size
  rw [mul_assoc] at H
  have T:= lost_multi (p:=q*(p+1)-1) (d:=d) univ (base r f)
    (by rw [Nat.sub_add_cancel (show 0<q*(p+1) from Nat.mul_pos (NeZero.pos q) (Nat.succ_pos p)),card_univ];exact H)
    (by rw [Nat.sub_add_cancel (show 0<q*(p+1) from Nat.mul_pos (NeZero.pos q) (Nat.succ_pos p))];exact h.stripe_le C) z
  rw [Nat.sub_add_cancel (show 0<q*(p+1) from Nat.mul_pos (NeZero.pos q) (Nat.succ_pos p))] at T
  exact T

theorem Multi.switch [Fact q.Prime] [NeZero r] (h:Multi (r*q^a) (s*q^k) p d f)
    (C:(r*s).Coprime (q^a*q^k)) (ha:0<a) (wide:Enough (q^a) a p d) (A:Anchor S) :
    Stays (fun x:ℕ=>scene p f (x:ZMod (r*q^a))⊆S) r := by
  intro x y e D
  have E := (ZMod.natCast_eq_natCast_iff x y r).mpr e
  have co:=C.of_dvd (dvd_mul_right r s) (dvd_mul_right (q^a) (q^k))
  rw [←view_eq co x (x:ZMod r) rfl] at D
  rw [←view_eq co y (x:ZMod r) E.symm]
  exact (h.submulti C (x:ZMod r)).support_power ha wide A D _
end Torus.Near
