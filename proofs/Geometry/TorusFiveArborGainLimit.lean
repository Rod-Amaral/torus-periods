import TorusFiveArborGainSeat
namespace Torus.Pencil.Trio.Gain
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

variable {L:Label z} {D E F:ℕ}

theorem sixLimit (H:Slim b z) (P:six (frequent L) (single L) c) (N:r≠0):
    pile z c r%3=0:=by
  have B (s:T):seat z s c 2 (next z s (L.A s)):=pairSeat H (P.2 s).2.1 (P.2 s).1
  have G (s:T):=forcedAt H (P.2 s).2 (P.2 s).1 (B (s+1)) (B (s-1)) N
  have X:=G 0
  have Y:=G (0+1)
  have Z:=G (0-1)
  rw [iPlus,add_sub_cancel_right] at Y
  rw [sub_add_cancel,iMinus] at Z
  exact sixCheck _ _ _ r ⟨_,Nat.lt_succ_iff.mpr (ceiling3 H (B 0) N)⟩ N X Y Z

theorem fourLimit (H:Slim b z) (P:four (frequent L) (single L) i) (N:r≠0):
    pile z (frequent L i) r%3=0:=by
  have U:=pairSeat H P.2.1.1 (rfl:frequent L i=frequent L i)
  have V:=singleSeat L P.2.2.1
  have W:=singleSeat L P.2.2.2
  have X:=forcedAt H P.2.1 rfl V W N
  have Y:=limitAt H V (by rw [iPlus];exact W :seat z (i+1+1) (frequent L i) 1
    (next z (i-1) (L.C (i-1)))) (by rw [add_sub_cancel_right];exact U :
      seat z (i+1-1) (frequent L i) 2 (next z i (L.A i))) r
  have Z:=limitAt H W (by rw [sub_add_cancel];exact U :seat z (i-1+1) (frequent L i) 2
    (next z i (L.A i))) (by rw [iMinus];exact V :seat z (i-1-1) (frequent L i) 1
    (next z (i+1) (L.C (i+1)))) r
  exact fourCheck _ _ _ r ⟨_,Nat.lt_succ_iff.mpr (ceiling3 H U N)⟩ N X Y Z

theorem commonDigit (H:Slim b z) (U:seat z i c 2 u) (V:seat z (i+1) c 2 v)
    (W:seat z (i-1) c 1 w) (low:∀r:T,r≠0 → pile z c r=1):u=v ∧ u=w:=by
  apply fiveCheck
  intro r N
  refine ⟨(limitAt H U V W r).trans (low r N).le,le_trans ?_ (low r N).le,le_trans ?_ (low r N).le⟩
  · apply limitAt H V
    · rw [iPlus];exact W
    rw [add_sub_cancel_right];exact U
  apply limitAt H W
  · rw [sub_add_cancel];exact U
  rw [iMinus];exact V

theorem seatDigit (G:seat z i c D u) (E:color z i j=c):next z i j=u:=by
  obtain ⟨_,_,_,F⟩:=G
  have P:1≤cell z i c (next z i j):=by
    unfold cell
    apply le_trans _ (single_le_sum (fun _ _=>Nat.zero_le _) (mem_univ j))
    rw [ite_eq_left ⟨E,rfl⟩]
  by_contra v
  rw [F,oneIf,ite_eq_right (Ne.symm v),mul_zero] at P
  contradiction

theorem fiveLimit (H:Slim b z) (P:five (frequent L) (single L) i):
    ¬(pile z (frequent L i) 1=1 ∧ pile z (frequent L i) 2=1):=by
  let c:=frequent L i
  have U:=pairSeat H P.2.2.2.1 (rfl:frequent L i=c)
  have V:=pairSeat H P.2.2.2.2.1 P.2.1.symm
  have W:=singleSeat L P.2.2.1.symm
  intro T1
  have low (r:T) (N:r≠0):pile z c r=1:=by
    rcases cases3 r with rfl|rfl|rfl
    · contradiction
    · exact T1.1
    exact T1.2
  obtain ⟨X,Y⟩:=commonDigit H U V W low
  rw [←X] at V
  rw [←Y] at W
  have Row (l:T):∃D,seat z l c D (next z i (L.A i)):=by
    have E:∀a b:T,b=a ∨ b=a+1 ∨ b=a-1:=by decide
    rcases E i l with rfl|rfl|rfl
    · exact ⟨2,U⟩
    · exact ⟨2,V⟩
    exact ⟨1,W⟩
  have Q:pile z c 1≤0:=by
    unfold pile
    apply Finset.sup_le
    intro x hx
    obtain ⟨l,t,rfl⟩:=split9 x (mem_range.mp hx)
    simp only [(pos_color l t).1,(pos_color l t).2]
    split
    next E=>
      obtain ⟨D,G⟩:=Row l
      obtain ⟨A,I⟩:=Row (l+1)
      obtain ⟨B,J⟩:=Row (l-1)
      have M:=beam H E I J 1
      rw [seatDigit G E] at M
      simp [scan,oneIf,sub_eq_add_neg] at M
      have P1:=low 1 (by decide)
      rw [pile_at H E,peak,load_step H.good.lip,M] at P1
      rw [pos,load_step H.good.lip,M]
      omega
    exact le_rfl
  rw [low 1 (by decide)] at Q
  contradiction

#print axioms sixLimit
#print axioms fourLimit
#print axioms fiveLimit

end Torus.Pencil.Trio.Gain
