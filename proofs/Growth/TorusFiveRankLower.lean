import TorusFiveRankNine
namespace Torus.Distribution.Rank
open Finset
open scoped Classical
variable {N Y K D d m p q r n t k a u x b h s H X P Z U V E L B A R W G:ℕ} {S T:Finset ℕ}

def lowerCost (k u:ℕ) := 18*(16^k*k.factorial*32^(u+2))

theorem miss_lower (hy:43<scaleTop t) (ht:0<t) (room:16*(k+1)*(k+4)≤32^u)
    (lo:scaleTop (t+u)≤N) (hi:N≤scaleTop (t+u+1)) :
    t^k*N ≤ lowerCost k u*32^t*(missing (k+2) N).card:=by
  let Y:=(16*(k+1))^(32^t)
  have cut:43<Y:=hy.trans_le (Nat.pow_le_pow_left (by omega:2≤16*(k+1)) _)
  have fit:4*Y^2*Y^k≤N/9:=by
    apply (Nat.le_div_iff_mul_le (by decide:0<9)).mpr
    apply le_trans _ lo
    calc
      _ = 36*Y^(k+2):=by rw [pow_add];ring
      _ ≤ Y^2*Y^(k+2):=Nat.mul_le_mul_right _ ((show 36≤Y by omega).trans
        (Nat.le_pow (by decide:0<2)))
      _ = Y^(k+4):=by rw [←pow_add,show 2+(k+2)=k+4 by omega]
      _ ≤ ((2^(16*(k+1)))^(32^t))^(k+4):=Nat.pow_le_pow_left
        (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _) _
      _ ≤ _:=by
        unfold scaleTop
        rw [←pow_mul,←pow_mul,pow_add 32]
        apply Nat.pow_le_pow_right (by decide)
        rw [mul_comm (16*(k+1)),mul_assoc]
        exact Nat.mul_le_mul_left _ ((mul_comm _ _).le.trans room)
  obtain ⟨S,hS⟩:=Surge.stock (H:=k+1) (by omega) ht (Y:=Y) rfl
  have sm:Surge.Stock (k+1) t Y k S:=
    ⟨hS.1,fun W le=>(Nat.mul_le_mul_right _ (by omega)).trans (hS.2 W le)⟩
  have w:=Surge.supply_count (by omega:0<k+1) sm le_rfl (by omega) fit
    ((Nat.div_le_self _ _).trans hi)
  have min:0<N/9:=lt_of_lt_of_le (by have p:0<Y:=lt_trans (by decide:0<43) cut;positivity) fit
  have v:=(w.trans (Nat.mul_le_mul_left _ (nine_tray hS (by omega))))
  calc
    _ ≤ t^k*(18*(N/9)):=Nat.mul_le_mul_left _ (by omega)
    _ = 18*(t^k*(N/9)):=by ring
    _ ≤ _:=by
      apply (Nat.mul_le_mul_left _ v).trans
      rw [show t+u+2=u+2+t by omega,pow_add 32 (u+2)]
      unfold lowerCost
      exact le_of_eq (by ring)

#print axioms miss_lower

end Torus.Distribution.Rank
