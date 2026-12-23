import TorusFiveArborOrbitRayBlendHalf
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}

variable {u v w s x y z:ℕ}


def dyad (q i:ℕ):=Nat.log 2 (q^i)

def band (q i:ℕ):=32*q^i/2^(dyad q i)

theorem band_bounds (Q:0<q) (i:ℕ):32≤band q i ∧ band q i<64:=by
  have B:2^(dyad q i)≤q^i:=Nat.pow_log_le_self _ (Nat.pow_pos Q).ne'
  have C:q^i<2^(dyad q i)*2:=by
    rw [←pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _
  constructor
  · apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    exact Nat.mul_le_mul_left _ B
  apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
  omega

theorem band_collision (Q:0<q):∃i j:ℕ,i<j ∧ band q i=band q j:=by
  let f:Fin 33→Fin 32:=fun i=>⟨band q i-32,by have :=band_bounds Q i;omega⟩
  obtain ⟨i,j,D,X⟩:=Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have E:band q i-32=band q j-32:=congrArg Fin.val X
  have Z:band q i=band q j:=by have :=band_bounds Q i;have :=band_bounds Q j;omega
  rcases lt_or_gt_of_ne D with I|I
  · exact ⟨i,j,I,Z⟩
  exact ⟨j,i,I,Z.symm⟩

theorem band_compare (Q:0<q) (E:band q u=band q v):
    32*(q^u*2^(dyad q v))<33*(q^v*2^(dyad q u)):=by
  have U:=(Nat.div_lt_iff_lt_mul (show 0<2^(dyad q u) by positivity)).mp
    (show 32*q^u/2^(dyad q u)<band q u+1 from Nat.lt_succ_self _)
  have V:=(Nat.le_div_iff_mul_le (show 0<2^(dyad q v) by positivity)).mp
    (show band q u≤32*q^v/2^(dyad q v) from E.le)
  have L:=Nat.mul_lt_mul_of_pos_right U (show 0<2^(dyad q v) by positivity)
  have H:=Nat.mul_le_mul_right (2^(dyad q u)) V
  have B:=Nat.mul_le_mul_right (2^(dyad q u)) (Nat.mul_le_mul_right (2^(dyad q v))
    (band_bounds Q u).1)
  have G:=Nat.mul_lt_mul_of_pos_left L (show 0<32 by decide)
  nlinarith only [H,B,G]


end Torus.Duplex.Ridge.Palette
