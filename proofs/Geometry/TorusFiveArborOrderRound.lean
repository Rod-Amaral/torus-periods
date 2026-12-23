import TorusFiveArborOrderBudget
import TorusFiveArborLevel729
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

namespace Orders
variable {q J K M L:ℕ} {w:ℕ→ℤ} {g:ℕ→ℕ}

theorem sliceDivisor (H:Lip p z) (J₁:J≤a) (s:F):
    p^(max J (a-d))∣slice (a+1) d J s z x:=by
  let G (y:ℕ):ℕ:=if Exact p J ((y:ℤ)-x) ∧ matchAt p d J s ((y:ℤ)-x) (z y-z x) then 1 else 0
  have E:slice (a+1) d J s z x=p^J*∑y∈range (p^(a+1)),G y:=by
    unfold slice
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    by_cases Q:Exact p J ((y:ℤ)-x)
    · rw [ite_eq_left Q,wt_exact _ _ (by omega:J<a+1) Q]
      simp [G,Q,mul_ite]
    simp [Q,G]
  have C:∀u v:ℕ,(p:ℤ)^(J+1+d)∣(v:ℤ)-u → G v=G u:=by
    intro u v B
    have I:((u:ℤ)-x)≡((v:ℤ)-x) [ZMOD (p:ℤ)^(J+1+d)]:=(Int.modEq_iff_dvd.mpr B).sub_right _
    have P:Exact p J ((u:ℤ)-x) ↔ Exact p J ((v:ℤ)-x):=by
      rw [Exact,Exact,(I.of_dvd (pow_dvd_pow _ (show J≤J+1+d by omega))).dvd_iff,
        (I.of_dvd (pow_dvd_pow _ (show J+1≤J+1+d by omega))).dvd_iff]
    have U:=(Int.modEq_iff_dvd.mpr (H B)).sub_right (z x)
    have V:=I.mul_left ((p:ℤ)^d*s.val)
    have A:matchAt p d J s ((u:ℤ)-x) (z u-z x) ↔ matchAt p d J s ((v:ℤ)-x) (z v-z x):=
      ⟨fun T=>(U.symm.trans T).trans V,fun T=>(U.trans T).trans V.symm⟩
    simp only [G,P,A]
  rw [E,show max J (a-d)=J+(a+1-(J+1+d)) by omega,pow_add]
  exact mul_dvd_mul_left _ (weight_divisor p G C)

theorem sliceRound (odd:2<p) (H:Lip p z) (J₁:J≤a)
    (Q:p^a≤2*slice (a+1) d J r z x):
    p^a+p^(max J (a-d))≤2*slice (a+1) d J r z x:=by
  obtain ⟨k,E⟩:=sliceDivisor (x:=x) (d:=d) H J₁ r
  let l:=max J (a-d)
  have K:p^a=p^l*p^(a-l):=by rw [←pow_add,Nat.add_sub_of_le (by unfold l;omega)]
  rw [E,mul_left_comm,K] at Q ⊢
  have A:0<p^l:=Nat.pow_pos (prime p).pos
  have B:=Nat.le_of_mul_le_mul_left Q A
  have R:Odd (p^(a-l)):=((prime p).odd_of_ne_two (by omega)).pow
  obtain ⟨l',C⟩:=R
  change p^l*p^(a-l)+p^l≤_
  rw [←Nat.mul_succ]
  exact Nat.mul_le_mul_left _ (by omega)

#print axioms sliceDivisor
#print axioms sliceRound

end Orders

end Depth

end Torus.Pencil.Arbor
