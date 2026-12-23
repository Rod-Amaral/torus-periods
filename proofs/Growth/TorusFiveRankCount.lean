import TorusFiveRankSpill
namespace Torus.Distribution.Rank
open Finset
open scoped Classical
variable {N Y K D d m p q r n t k a u x b h s H X P Z U V E L B A R W G:ℕ} {S T:Finset ℕ}

theorem population (hy:43<scaleTop t) (ht:0<t) (room:16*(k+1)*(k+4)≤32^u)
    (lo:scaleTop (t+u)≤N) (hi:N≤scaleTop (t+u+1)) :
    t^(k+1)*N ≤ 16^(k+1)*(k+1).factorial*32^(u+2)*32^t*(layer (k+2) N).card:=by
  let Y:=(16*(k+1))^(32^t)
  have cut:32≤Y:=by
    apply le_trans (show 32≤scaleTop t by omega)
    exact Nat.pow_le_pow_left (by omega:2≤16*(k+1)) _
  have fit:4*Y^2*Y^(k+1)≤N:=by
    apply le_trans _ lo
    calc
      _ ≤ Y*Y^2*Y^(k+1):=Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ = Y^(k+4):=by rw [←pow_succ',←pow_add,show 2+1+(k+1)=k+4 by omega]
      _ ≤ ((2^(16*(k+1)))^(32^t))^(k+4):=Nat.pow_le_pow_left
        (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _) _
      _ ≤ _:=by
        unfold scaleTop
        rw [←pow_mul,←pow_mul,pow_add 32]
        apply Nat.pow_le_pow_right (by decide)
        rw [mul_comm (16*(k+1)),mul_assoc]
        exact Nat.mul_le_mul_left _ ((mul_comm _ _).le.trans room)
  obtain ⟨S,hS⟩:=Surge.stock (H:=k+1) (by omega) ht (Y:=Y) rfl
  have w:=Surge.supply_count (by omega:0<k+1) hS le_rfl cut fit hi
  have inc:Surge.tray Y Y (k+1) S N⊆ layer (k+2) N:=by
    intro m h
    obtain ⟨a,r,p,eq,pr,big,pos,_,sub,num⟩:=Surge.mem_tray h
    have ban:p∉r.primeFactors:=fun z=>big.not_ge (hS.1 p (sub z)).2.1
    refine mem_filter.mpr ⟨mem_upto.mpr a,?_⟩
    rw [eq,Nat.primeFactors_mul pos.ne' pr.ne_zero,pr.primeFactors,union_comm,
      singleton_union,card_insert_of_notMem ban,num]
  apply w.trans
  rw [show t+u+2=u+2+t by omega,pow_add 32 (u+2),←mul_assoc]
  exact Nat.mul_le_mul_left _ (card_le_card inc)

#print axioms population

end Torus.Distribution.Rank
