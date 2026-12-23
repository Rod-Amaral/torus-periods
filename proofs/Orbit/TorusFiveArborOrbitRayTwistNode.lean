import TorusFiveArborOrbitRayTwist
namespace Torus.Duplex.Twist
open Digits Ovals Mix Finset
open scoped Classical
variable {a b d c r m n t p:ℕ}


inductive Tag (c r:ℕ)
  | solid (l:Fin r)
  | main (e:Fin c)
  | bar (e:Fin c)
  | rest (e:Fin c) (d:Tail)
deriving DecidableEq, Fintype

inductive Out (c r:ℕ)
  | solid (l:Fin r)
  | bar (e:Fin c)
  | rest (e:Fin c) (d:Tail)
deriving DecidableEq, Fintype

inductive Tone (c r:ℕ)
  | solid (l:Fin r) (u:F)
  | calm (e:Fin c) (w:Tail)
  | focus (e:Fin c) (x:B)
  | rest (e:Fin c) (d:Tail)
deriving DecidableEq, Fintype

inductive Site (c r:ℕ)
  | inside (e:Fin c) (d:F)
  | outside (o:Out c r)
deriving DecidableEq, Fintype

abbrev Node (c r:ℕ):=Tag c r × B × F

def high (d:Tail):F:=⟨d.val+2,by omega⟩
def low (u:F) (h:¬live u):Tail:=⟨u.val-2,by unfold live at h;omega⟩

def tone:Node c r→Tone c r
  | (.solid l,_,u)=>.solid l u
  | (.main e,_,u)=>if h:live u then .focus e 0 else .calm e (low u h)
  | (.bar e,x,u)=>.focus e (if x=0 then 1 else colour u)
  | (.rest e d,_,_)=>.rest e d

def site:Node c r→Site c r
  | (.solid l,_,_)=>.outside (.solid l)
  | (.main e,x,u)=>.inside e (if x=0 ∧ live u then 1 else 0)
  | (.bar e,x,_)=>if x=0 then .outside (.bar e) else .inside e 1
  | (.rest e d,x,_)=>if x=0 then .outside (.rest e d) else .inside e (high d)

def value:Node c r→F
  | (.main _,x,u)=>if x=0 ∧ live u then 6 else u^2
  | (_,_,u)=>u^2

theorem tags:Fintype.card (Tag c r)=r+17*c:=by
  rw [←Fintype.card_congr (Tag.proxyTypeEquiv c r)]
  simp [Tail]
  omega

theorem exits:Fintype.card (Out c r)=r+16*c:=by
  rw [←Fintype.card_congr (Out.proxyTypeEquiv c r)]
  simp [Tail]
  omega

theorem tones:Fintype.card (Tone c r)=17*r+32*c:=by
  rw [←Fintype.card_congr (Tone.proxyTypeEquiv c r)]
  simp [Tail,F,B]
  omega

end Torus.Duplex.Twist
