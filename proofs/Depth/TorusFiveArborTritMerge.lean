import TorusFiveArborTritDown
namespace Torus.Near.Trit
open Finset Tall
open scoped Classical
variable {b t p N k : ℕ} {I : Type} {U V:Finset I} {w:I→Fin t} {f:I→Point}
local notation "F" => ZMod 3

def Bound (R u v:ℕ):=u+1<R ∨ 2*u+v≤3*R

theorem merge (R u v:ℕ) (g h:F→ℕ)
    (le:∀c,g c≤h c) (E:∀c,Bound R (g c) (h c))
    (X:u≤∑c,g c) (Y:v≤∑c,h c) : Bound (R*3) u v:=by
  by_cases J:u+1<R*3
  · exact Or.inl J
  have B (c:F):g c≤R:=by
    have :=le c
    have :=E c
    unfold Bound at *
    omega
  have D (c:F) (_:c∈univ) : 2*g c+h c≤3*R:=by
    have P:=sum_le_card_nsmul (univ.erase c) g R (fun x _=>B x)
    rw [card_erase_of_mem (mem_univ c),card_univ,ZMod.card,smul_eq_mul] at P
    have G:(∑x∈univ.erase c,g x)≤2*R:=P
    have W:=add_sum_erase univ g (mem_univ c)
    have K:=E c
    unfold Bound at K
    omega
  have T:=sum_le_sum D
  rw [sum_add_distrib,←mul_sum,sum_const,card_univ,ZMod.card,smul_eq_mul] at T
  exact Or.inr (by omega)

theorem Board.bound (h:Board b U f w) :
    Bound (3^b) (rich U w 3).card (rich U w 2).card:=by
  induction b generalizing U f with
  | zero=>exact Or.inr h.leaf
  | succ b ih=>
    rw [pow_succ]
    have P:=Nat.pow_pos (by decide:0<3) (n:=b)
    by_cases Y:(rich U w 3).card+1<3^b*3
    · exact Or.inl Y
    by_cases T:3≤(rich U w 2).card
    case neg=>
      have :=cards U w
      exact Or.inr (by omega)
    have D:=h.agree (by omega) T
    exact merge _ _ _ (fun c=>(rich (part U (top f) c) w 3).card)
      (fun c=>(rich (part U (top f) c) w 2).card) (fun _=>cards _ _)
      (fun c=>ih (h.down c)) (D.share (by decide)) (D.share (by decide))

theorem Board.short (h:Board b U f w) (near:t=3^b+3):U.card+5≤3*t:=by
  have B:=h.bound
  unfold Bound at B
  have :=h.count
  have :=pairs_le U w
  omega
end Torus.Near.Trit
