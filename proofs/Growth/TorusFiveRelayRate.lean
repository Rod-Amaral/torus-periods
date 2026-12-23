import TorusFiveRelayPay
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d m n k p q t j r l:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a b t} {T:Finset (Fin t)} {i j k:Fin t}
variable [Fact q.Prime]

open scoped Classical
noncomputable section

def packLoss (q b t:ℕ) := 2*(q^b-t)/(q-2)
def meetFloor (q b t:ℕ) := 2*(t-packLoss q b t)-q^b

theorem Board.port_floor (F:Board q a b t) (odd:2<q) (x:ZMod 2) :
    t-packLoss q b t≤(F.ports x).card := by
  rw [F.port_size odd]
  have C:=solid_floor odd F x
  have E:q=(q-2)+2:=by omega
  have B:q*t=(q-2)*t+2*t:= by rw [←add_mul,←E]
  have H:(t-(F.solids x univ).card)*(q-2)≤2*(q^b-t):=by
    rw [Nat.sub_mul,mul_comm t,mul_comm (F.solids x univ).card,Nat.mul_sub]
    omega
  have W:=(Nat.le_div_iff_mul_le (by omega:0<q-2)).mpr H
  unfold packLoss;omega

theorem Board.pressure (F:Board q a b t) (odd:2<q) (cost:F.rate r) :
    t+r*meetFloor q b t≤2^a := by
  have h:=F.port_floor odd 0
  have g:=F.port_floor odd 1
  have u:=card_union_add_card_inter (F.ports 0) (F.ports 1)
  have m:=card_le_univ (F.ports 0 ∪ F.ports 1)
  rw [ZMod.card] at m
  have e:meetFloor q b t≤(F.ports 0 ∩ F.ports 1).card:=by unfold meetFloor;omega
  exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left r e) t)
    (F.billed odd (by decide:(0:ZMod 2)≠1) cost)

theorem Board.three_rate (F:Board 3 a b t) : F.rate 1 := by
  let G:Fair.Board a b t:=⟨F.h,F.ok⟩
  intro i k x y xy h c e
  exact Fair.cost (F:=G) (P:=(i,x)) (Q:=(k,y)) (by simp [xy]) h c e

theorem Board.higher_rate (F:Board q a b t) (big:23≤q) : F.rate (q-1) := by
  intro i k x y xy h c e
  rw [Meld.all_values big (P:=(i,x)) (Q:=(k,y)) xy h c e,
    Meld.all_values big (P:=(k,y)) (Q:=(i,x)) xy.symm c h e.symm]
  omega

theorem Board.three_limit (F:Board 3 a b t) : 7*t≤2^a+5*3^b := by
  have H:=F.pressure (by decide) F.three_rate
  have L:=F.port_size (by decide) 0
  have M:=F.port_floor (by decide) 0
  have G:=card_le_univ (F.ports 0)
  rw [ZMod.card] at G
  simp only [meetFloor,packLoss,show 3-2=1 by rfl,Nat.div_one,one_mul] at H M
  omega

#print axioms Board.three_limit
#print axioms Board.pressure
end

end Torus.Duplex.Ridge
