import TorusFiveTailMany
namespace Torus.Distribution
open Finset
variable {N Y K D d m p q r n t:ℕ} {S T:Finset ℕ}
variable {k a u x b:ℕ}

def seedSize (k:ℕ) := (4*(3*k+4)^2)^(3*k+4)

theorem tail_lower (le:N≤scaleTop t) (big:4096*seedSize k^3≤N) :
    N<32*32^t*seedSize k*(rareSet N k).card := by
  obtain ⟨m,hm,sm,many⟩ := seed (show 2≤3*k+4 by omega)
  apply (many_composites hm (le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left sm _)) big) le many).trans_le
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ sm)

theorem dense_upper (le:N≤scaleTop t) (hk:rate t^2≤k) :
    k^k*(rareSet N (4*k)).card ≤ N := by
  have v := Nat.factorial_mul_pow_le_factorial (m:=k) (n:=3*k)
  rw [show k+3*k=4*k by omega] at v
  have w : k^(3*k) ≤ (4*k).factorial := (Nat.pow_le_pow_left (Nat.le_succ k) _).trans
    ((Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)).trans v)
  have pd : 0<rate t := by unfold rate;omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos pd (n:=4*k))
  rw [←mul_assoc]
  apply le_trans _ (tail_upper le (4*k))
  apply Nat.mul_le_mul_right
  apply le_trans _ w
  rw [show 4*k=2*(2*k) by omega,pow_mul,show 3*k=2*k+k by omega,pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk _)

theorem dense_lower (le:N≤scaleTop t) (hk:rate t^2≤k) (pk:32≤k) (room:k^(157*k)≤N) :
    N<k^(54*k)*(rareSet N (4*k)).card := by
  have x : 3*(4*k)+4≤13*k := by omega
  have b : 4*(3*(4*k)+4)^2 ≤ k^4 := by
    apply (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left x 2)).trans
    have d := Nat.pow_le_pow_left pk 2
    rw [mul_pow,←mul_assoc,show 4=2+2 by decide,pow_add]
    apply Nat.mul_le_mul_right
    norm_num at d ⊢
    omega
  have c : seedSize (4*k)≤k^(52*k) := by
    unfold seedSize
    apply (Nat.pow_le_pow_left b _).trans
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have small : 4096≤k^k := le_trans (by decide : 4096≤32^3)
    ((Nat.pow_le_pow_left pk 3).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have big : 4096*seedSize (4*k)^3 ≤ N := by
    apply (Nat.mul_le_mul small (Nat.pow_le_pow_left c 3)).trans
    rwa [←pow_mul,←pow_add,show k+52*k*3=157*k by omega]
  apply (tail_lower le big).trans_le
  apply Nat.mul_le_mul_right
  have h : t≤k := by
    have := Nat.le_self_pow (by decide : 2≠0) (rate t)
    unfold rate at *
    omega
  have d : 32^t ≤ k^k := (Nat.pow_le_pow_left pk _).trans (Nat.pow_le_pow_right (by omega) h)
  apply (Nat.mul_le_mul (Nat.mul_le_mul (by omega:32≤k^k) d) c).trans
  rw [←pow_add,←pow_add,show k+k+52*k=54*k by omega]

theorem far_tail (le:N≤scaleTop t) (hk:rate t^2≤k) (pk:32≤k) (room:k^(157*k)≤N) :
    k^k*(rareSet N (4*k)).card≤N ∧ N<k^(54*k)*(rareSet N (4*k)).card :=
  ⟨dense_upper le hk,dense_lower le hk pk room⟩

#print axioms tail_lower
#print axioms far_tail
end Torus.Distribution
