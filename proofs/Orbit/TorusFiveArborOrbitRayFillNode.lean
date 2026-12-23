import TorusFiveArborOrbitRayFill
namespace Torus.Duplex.Fill
open Digits Ovals Mix Finset
open scoped Classical
variable {a b d c r m n t p q:ℕ} [Fact q.Prime]


variable [S:Scheme q]

inductive Tag (q c r:ℕ) [Fact q.Prime]
  | solid (l:Fin r)
  | main (e:Fin c)
  | bar (e:Fin c)
  | rest (e:Fin c) (d:Tail q)
deriving DecidableEq, Fintype

inductive Out (q c r:ℕ) [Fact q.Prime]
  | solid (l:Fin r)
  | bar (e:Fin c)
  | rest (e:Fin c) (d:Tail q)
deriving DecidableEq, Fintype

inductive Tone (q c r:ℕ) [Fact q.Prime] [Scheme q]
  | solid (l:Fin r) (u:ZMod q)
  | calm (e:Fin c) (w:Quiet q)
  | focus (e:Fin c) (x:C q)
  | rest (e:Fin c) (d:Tail q)
deriving DecidableEq, Fintype

inductive Site (q c r:ℕ) [Fact q.Prime]
  | inside (e:Fin c) (d:ZMod q)
  | outside (o:Out q c r)
deriving DecidableEq, Fintype

abbrev Node (q c r:ℕ) [Fact q.Prime]:=Tag q c r × B × ZMod q

def high (d:Tail q):ZMod q:=d.val
def low (u:ZMod q) (h:¬live u):Quiet q:=⟨u,h⟩

def tone:Node q c r→Tone q c r
  | (.solid l,_,u)=>.solid l u
  | (.main e,x,u)=>if h:live u then .focus e (if x=0 then mark u else 0) else .calm e (low u h)
  | (.bar e,x,u)=>.focus e (if x=0 then fixed q else colour u)
  | (.rest e d,_,_)=>.rest e d

def site:Node q c r→Site q c r
  | (.solid l,_,_)=>.outside (.solid l)
  | (.main e,x,u)=>.inside e (if x=0 ∧ live u then 1 else 0)
  | (.bar e,x,_)=>if x=0 then .outside (.bar e) else .inside e 1
  | (.rest e d,x,_)=>if x=0 then .outside (.rest e d) else .inside e (high d)

def value:Node q c r→ZMod q
  | (.main _,x,u)=>if x=0 ∧ live u then tip u else u^2
  | (_,_,u)=>u^2


theorem tags:Fintype.card (Tag q c r)=r+q*c:=by
  rw [←Fintype.card_congr (Tag.proxyTypeEquiv q c r)]
  simp [tail_size]
  have :=Nat.mul_le_mul_right c S.odd.le
  rw [mul_comm c (q-2),Nat.sub_mul]
  omega

theorem exits:Fintype.card (Out q c r)=r+(q-1)*c:=by
  rw [←Fintype.card_congr (Out.proxyTypeEquiv q c r)]
  simp [tail_size]
  have :=Nat.mul_le_mul_right c S.odd.le
  rw [mul_comm c (q-2),Nat.sub_mul,Nat.sub_mul,one_mul]
  omega

end Torus.Duplex.Fill
