import TorusFiveArborTrineCharge
namespace Torus.Pencil.Arbor.Depth.Trine
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
variable {C I J K L:ZMod 3}

theorem Bill.ascend (V:Bill a t D b j (child z i) (f ∘ put i) B)
    (L:Lip 3 z) (P:PartialPrefix 3 (a+t+3) D z f B) (U:Dense (a+t+2) (f ∘ put i) B):
    Bill a (t+1) D b (j+1) z f B:=by
  obtain ⟨x,X,C,K⟩:=V
  have E:=late_charge L P (i:=i) X C b
  rw [show a+t+2+1=a+t+3 by omega] at E
  refine ⟨put i x,put_lt i X,C,?_⟩
  unfold Dense at U
  rw [←add_assoc a t 1,show a+t+1+2=a+t+3 by omega,pow_succ' 3 (a+t+2)]
  rw [show (12*(a+1)+2*(j+1))*3^(a+t+1+1)=
    3*((12*(a+1)+2*j)*3^(a+t+1))+2*3^(a+t+2) by
      rw [pow_succ' 3 (a+t+1)]
      ring]
  omega

theorem Node.limit (S:Node a t D c n z f) (W:Bill a t D (a+c) j z f B):
    j≤6*c+12:=by
  obtain ⟨x,X,_,K⟩:=W
  have Z:=late_limit S.proof.good S.exact_height X
  rw [show a+t+1+1=a+t+2 by omega] at Z
  have E:(12*(a+1)+2*j)*3^(a+t+1)≤(6*(2*(a+c+1)+1)+18)*3^(a+t+1):=by
    rw [add_mul (6*_ : ℕ) 18,mul_assoc]
    rw [pow_succ' 3 (a+t+1)] at K
    omega
  have :=Nat.le_of_mul_le_mul_right E (Nat.pow_pos (by decide:0<3))
  omega
end Torus.Pencil.Arbor.Depth.Trine
