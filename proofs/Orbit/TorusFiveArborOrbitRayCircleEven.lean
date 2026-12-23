import TorusFiveArborOrbitRayCircleOdd
namespace Torus.Duplex.Circle
open Digits Ovals Mix Finset
open scoped Classical
noncomputable section
variable {n m k i j l a b:ℕ}


theorem projected_anti (K:2≤k) (O:Odd m) (E:n=k*m) (i:ℕ):
    shade k (i%(2*k))≠shade k (((i+n)%(2*n))%(2*k)):=by
  have D:2*k∣2*n:=⟨m,by rw [E,mul_assoc]⟩
  have V:n%(2*k)=k:=by
    obtain ⟨z,Z⟩:=O
    rw [E,Z,show k*(2*z+1)=k+2*k*z by ring,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  have T:=shade_anti (by omega:0<k) (Nat.mod_lt i (by omega:0<2*k))
  rwa [Nat.mod_mod_of_dvd _ D,Nat.add_mod,V]

theorem projected_flip (K:2≤k) (D:2*k∣2*n)
    (H:(i+j)%(2*n)=1 ∨ (i+j)%(2*n)=1+2*k):
    shade k (i%(2*k))≠shade k (j%(2*k)):=by
  apply shade_flip (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
  left
  rw [Nat.mod_add_mod,Nat.add_mod_mod,←Nat.mod_mod_of_dvd _ D]
  rcases H with H|H
  · rw [H,Nat.mod_eq_of_lt (by omega)]
  rw [H,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

def even_frame (N:n%2=0) (K:2≤k) (M:3≤m) (O:Odd m) (E:n=k*m):Frame n where
  large:=by nlinarith
  a:=1
  b:=1+2*k
  paint:=fun i=>shade k (i%(2*k))
  distinct:=by omega
  shape:=by
    intro u H
    have :=Nat.mul_le_mul_left k M
    omega
  anti:=fun i _=>projected_anti K O E i
  flip:=fun _ _ _ _ _ H=>projected_flip K ⟨m,by rw [E,mul_assoc]⟩ H

theorem exists_frame (N:3≤n) (H:∀e:ℕ,2*n≠2^e):Nonempty (Frame n):=by
  by_cases O:n%2=1
  · exact ⟨odd_frame N O⟩
  obtain ⟨e,m,M,E⟩:=Nat.exists_eq_two_pow_mul_odd (show n≠0 by omega)
  have K:2≤2^e:=by
    by_contra! L
    rw [show 2^e=1 by have :0<2^e:=(by positivity);omega,one_mul] at E
    obtain ⟨z,Z⟩:=M
    omega
  have W:3≤m:=by
    by_contra! L
    obtain ⟨z,Z⟩:=M
    rw [show m=1 by omega,mul_one] at E
    exact H (e+1) (by rw [E,pow_succ,mul_comm])
  exact ⟨even_frame (by omega) K W M E⟩

end
end Torus.Duplex.Circle
