import TorusFiveRelayPorts
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d m n k p q t j r l:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a b t} {T:Finset (Fin t)} {i j k:Fin t}
variable [Fact q.Prime]

open scoped Classical
noncomputable section

def Board.premium (F:Board q a b t) (x y:ZMod 2) (z:ZMod (q^b)) :=
  ∑ i:Fin t, if F.e (i,x)=z then F.extra x y i else 0

theorem Board.sheet_cost (F:Board q a b t) (xy:x≠y) (odd:2<q) :
    t+∑ z,F.premium x y z ≤ 2^a := by
  unfold Board.premium
  rw [sum_comm]
  simpa using F.spread odd xy

theorem Board.paid (F:Board q a b t) (hi:F.Solid (i,x)) (hk:F.Solid (k,y))
    {z:ZMod (q^b)} (e:F.e (i,x)=z) (f:F.e (k,y)=z) :
    (F.pal (i,x)).card ≤ 1 + F.premium x y z := by
  have H := single_le_sum (s:=univ) (f:=fun j:Fin t=>
    if F.e (j,x)=z then F.extra x y j else 0) (fun _ _=>Nat.zero_le _) (mem_univ i)
  have p:F.e (i,x)∈F.ports y:=Board.port_mem.mpr ⟨k,hk,f.trans e.symm⟩
  rw [ite_eq_left e,Board.extra,Board.tokens,ite_eq_left (And.intro hi p)] at H
  unfold Board.premium
  omega

def Board.rate (F:Board q a b t) (r:ℕ) : Prop :=
  ∀ (i k:Fin t) (x y:ZMod 2), x≠y → F.Solid (i,x) → F.Solid (k,y) →
    F.e (i,x)=F.e (k,y) → 2*(r+1)≤(F.pal (i,x)).card+(F.pal (k,y)).card

theorem Board.billed (F:Board q a b t) (odd:2<q) (xy:x≠y) (cost:F.rate r) :
    t+r*(F.ports x ∩ F.ports y).card ≤ 2^a := by
  let Z:=F.ports x ∩ F.ports y
  have sc (z:ZMod (q^b)) :
      (if z∈Z then 2*(r+1)-2 else 0) ≤ F.premium x y z+F.premium y x z := by
    split
    · rename_i hz
      obtain ⟨p,h⟩:=mem_inter.mp hz
      obtain ⟨i,hi,e⟩:=Board.port_mem.mp p
      obtain ⟨j,hj,g⟩:=Board.port_mem.mp h
      have A:=F.paid hi hj e g
      have B:=F.paid hj hi g e
      have C:=cost i j x y xy hi hj (e.trans g.symm)
      omega
    exact Nat.zero_le _
  have K:=sum_le_sum (s:=univ) (fun z _=>sc z)
  rw [sum_ite_mem univ Z (fun _=>2*(r+1)-2),univ_inter,sum_const,smul_eq_mul,
    sum_add_distrib,show Z.card*(2*(r+1)-2)=2*(r*Z.card) by rw [show 2*(r+1)-2=2*r by omega];ring] at K
  have A:=F.sheet_cost xy odd
  have B:=F.sheet_cost xy.symm odd
  change t+r*Z.card≤2^a
  omega

#print axioms Board.billed
end

end Torus.Duplex.Ridge
