import TorusFiveQuadPeriod
namespace Torus.Interleave.Denser
open Digits
variable {a p k t j x y z r s n e g v w d h b l : ℕ}
variable {i m o:Group a p}

def length (h:ℕ) := max 1 ((h+1)/2)
abbrev block (t h:ℕ) (i:Group a p) := piece h (length h) (Cell a t i)

theorem one_pair (big:p≤2^t)
    (X:(2:ℤ)^(h+1)∣Cell a t m-Cell a t i) (Y:(2:ℤ)^h∣Cell a t o-Cell a t i):
    (2:ℤ)^((h+1)/2)∣area (col i) (col m) (col o) (block t h i) (block t h m) (block t h o):=by
  have P:= (unpack_bits i.2.1.isLt m.2.1.isLt (i.2.2.isLt.trans_le big)
    (m.2.2.isLt.trans_le big) X).2
  have Q:= (unpack_bits i.2.1.isLt o.2.1.isLt (i.2.2.isLt.trans_le big)
    (o.2.2.isLt.trans_le big) Y).2
  have E:1≤length h:=le_max_left _ _
  have B:=(piece_dvd ((pow_dvd_pow _ (Nat.le_succ h)).trans X) E).mpr X
  apply dvd_sub (dvd_mul_of_dvd_left P _)
  apply (pow_dvd_pow _ (by omega:(h+1)/2≤1+h/2)).trans
  rw [pow_add]
  exact mul_dvd_mul B Q

theorem two_area (big:p≤2^t)
    (G:Agree h (Cell a t i) (Cell a t m) (Cell a t o)):
    (2:ℤ)^((h+1)/2)∣area (col i) (col m) (col o) (block t h i) (block t h m) (block t h o):=by
  rcases G.pair with D|D|D
  · exact one_pair big D G.2
  · convert one_pair big D G.rotate.2 using 1
    unfold area
    ring
  convert one_pair big D G.rotate.rotate.2 using 1
  unfold area
  ring

theorem bounds (t h:ℕ) (i:Group a p):0≤block t h i ∧ block t h i≤(2:ℤ)^((h+1)/2):=by
  refine ⟨Int.emod_nonneg _ (by positivity),?_⟩
  have E:block t h i<(2:ℤ)^(length h):=Int.emod_lt_of_pos _ (by positivity)
  unfold length at E
  by_cases B:1≤(h+1)/2
  · rw [max_eq_right B] at E;exact E.le
  rw [show (h+1)/2=0 by omega] at E ⊢
  norm_num at E ⊢
  omega

theorem area_test (odd:Nat.Coprime 2 p) (big:p≤2^t)
    (G:Agree h (Cell a t i) (Cell a t m) (Cell a t o))
    (D:(p:ℤ)∣area (col i) (col m) (col o) (block t h i) (block t h m) (block t h o)):
    Straight t h (length h) i m o:=by
  have C:IsCoprime ((2:ℤ)^((h+1)/2)) (p:ℤ):=by simpa using (odd.pow_left ((h+1)/2)).isCoprime
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (C.mul_dvd (two_area big G) D)
  rw [←Int.ofNat_lt,Int.natCast_natAbs,Int.natCast_natAbs,abs_of_nonneg
    (by have:=i.2.2.isLt;positivity:0≤(2:ℤ)^((h+1)/2)*p)]
  exact area_small i.2.2.isLt m.2.2.isLt o.2.2.isLt (bounds _ _ _).1 (bounds _ _ _).1
    (bounds _ _ _).1 (bounds _ _ _).2 (bounds _ _ _).2 (bounds _ _ _).2 (by positivity)

end Torus.Interleave.Denser
