import TorusFiveArborOrbitRayVolume

namespace Torus.OrbitRay
open Finset TangentProof
open scoped Classical
noncomputable section

variable {p q m n k N c : ℕ} {I:Type} {f:I→Point} {U:Finset I} {i j l:I} {g:Point→Point→ℕ}

theorem Law.product (H:Law m n c g) (S:Finset ℕ)
    (hp:∀p∈S,Nat.Prime p) (co:∀p∈S,Nat.Coprime (m*n) p):
    Law (m*∏p∈S,p) (n*∏p∈S,p) ((∏p∈S,(p+1))*c) g:=by
  induction S using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty,mul_one,mul_one,one_mul]; exact H
  | @insert p S e ih =>
    have pp:=hp p (mem_insert_self ..)
    have:Fact p.Prime:=⟨pp⟩
    have q:=co p (mem_insert_self ..)
    have sp:Nat.Coprime (∏t∈S,t) p:=Nat.Coprime.prod_left fun t ht=>
      (Nat.coprime_primes (hp _ (mem_insert_of_mem ht)) pp).mpr (by rintro rfl; contradiction)
    have sp':Nat.Coprime ((m*∏t∈S,t)*(n*∏t∈S,t)) p:=
      ((Nat.coprime_mul_iff_left.mp q).1.mul_left sp).mul_left ((Nat.coprime_mul_iff_left.mp q).2.mul_left sp)
    rw [prod_insert e,prod_insert e,mul_comm p,←mul_assoc,←mul_assoc n,mul_assoc (p+1)]
    intro I
    exact Law.extend (ih (fun t ht=>hp _ (mem_insert_of_mem ht))
      (fun t ht=>co _ (mem_insert_of_mem ht))) (sp'.mul_right sp')

theorem squarefree [NeZero m] [NeZero n] (hb:tau m n≤k) (S:Finset ℕ)
    (hp:∀p∈S,Nat.Prime p) (co:∀p∈S,Nat.Coprime (m*n) p):
    (m*n+(k-2))*tau (m*∏p∈S,p) (n*∏p∈S,p)≤m*n*((∏p∈S,(p+1))+1)*(k-1):=by
  have hm:=NeZero.pos m
  have hn:=NeZero.pos n
  have hs:0<∏p∈S,p:=prod_pos (fun p h=>(hp _ h).pos)
  rw [mul_assoc,add_mul _ 1,one_mul]
  exact vol_tau (Law.product (charge_law hm hb) S hp co)
    ((Near.Trit.two_any hm).trans hb) (Nat.mul_pos hm hs) (Nat.mul_pos hn hs)

theorem prime_cross [NeZero m] [NeZero n] (hp:p.Prime) (co:Nat.Coprime (m*n) p)
    (hb:tau m n≤k): (m*n+(k-2))*tau (m*p) (n*p)≤m*n*(p+2)*(k-1):=by
  simpa only [prod_singleton] using squarefree hb {p} (by simpa using hp) (by simpa using co)

end
end Torus.OrbitRay
