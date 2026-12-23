import TorusFiveArborGainPile
namespace Torus.Pencil.Trio.Gain
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

variable {L:Label z} {D E F:ℕ}

def seat (z:ℕ→ℤ) (i c:T) (D:ℕ) (u:T):Prop:=
  ∃j:T,color z i j=c ∧ next z i j=u ∧ ∀t:T,cell z i c t=D*oneIf u t

theorem pairSeat (H:Slim b z) (P:openRay (frequent L) (single L) i)
    (Q:frequent L i=c):seat z i c 2 (next z i (L.A i)):=by
  refine ⟨L.A i,Q,rfl,fun t=>?_⟩
  rw [←Q,L.cell_pair,←closePair H P,two_mul]

theorem singleSeat (L:Label z) (Q:single L i=c):seat z i c 1 (next z i (L.C i)):=by
  refine ⟨L.C i,Q,rfl,fun t=>?_⟩
  rw [←Q,L.cell_single,one_mul]

def scan (E F:ℕ) (u v w r:T):ℕ:=E*oneIf v (u+r)+F*oneIf w (u-r)

theorem beam (H:Slim b z) (Q:color z i j=c)
    (V:seat z (i+1) c E v) (W:seat z (i-1) c F w) (r:T):
    cross 1 2 r z i j.val=scan E F (next z i j) v w r:=by
  obtain ⟨_,_,_,P⟩:=V
  obtain ⟨_,_,_,R⟩:=W
  rw [third H.good.lip H.flat,Q,P,R]
  rfl

theorem ceiling3 (H:Slim b z) (P:seat z i c D u) (N:r≠0):pile z c r≤3:=by
  obtain ⟨j,G,_,_⟩:=P
  rw [pile_at H G]
  exact peak_le (a:=1) H.good (pos_in i j) 2 N

theorem limitAt (H:Slim b z) (P:seat z i c D u) (V:seat z (i+1) c E v)
    (W:seat z (i-1) c F w) (r:T):scan E F u v w r≤pile z c r:=by
  obtain ⟨j,G,rfl,_⟩:=P
  rw [pile_at H G,peak,load_step H.good.lip,beam H G V W]
  omega

theorem forcedAt (H:Slim b z) (P:rich (frequent L) (single L) i)
    (Q:frequent L i=c) (V:seat z (i+1) c E v) (W:seat z (i-1) c F w) (N:r≠0):
    scan E F (next z i (L.A i)) v w r≤pile z c r ∧
    scan E F (next z i (L.A i)) v w r%3=pile z c r%3:=by
  have B:color z i (L.A i)=c:=Q
  rw [pile_at H B,peak,richZero (j:=L.A i) H P rfl N,load_step H.good.lip,beam H B V W]
  constructor <;> omega

theorem iPlus (i:T):i+1+1=i-1:=by revert i;decide
theorem iMinus (i:T):i-1-1=i+1:=by revert i;decide

theorem sixCheck:∀(u v w r:T) (a:Fin 4),r≠0 →
    (scan 2 2 u v w r≤a ∧ scan 2 2 u v w r%3=a.val%3) →
    (scan 2 2 v w u r≤a ∧ scan 2 2 v w u r%3=a.val%3) →
    (scan 2 2 w u v r≤a ∧ scan 2 2 w u v r%3=a.val%3) → a.val%3=0:=by decide

theorem fourCheck:∀(u v w r:T) (a:Fin 4),r≠0 →
    (scan 1 1 u v w r≤a ∧ scan 1 1 u v w r%3=a.val%3) →
    scan 1 2 v w u r≤a → scan 2 1 w u v r≤a → a.val%3=0:=by decide

theorem fiveCheck:∀u v w:T,(∀r:T,r≠0 →
    scan 2 1 u v w r≤1 ∧ scan 1 2 v w u r≤1 ∧ scan 2 2 w u v r≤1) →
    u=v ∧ u=w:=by decide

#print axioms sixCheck
#print axioms fourCheck
#print axioms fiveCheck

end Torus.Pencil.Trio.Gain
