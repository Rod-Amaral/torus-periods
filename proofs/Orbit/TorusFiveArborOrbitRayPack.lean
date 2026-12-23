import TorusFiveArborOrbitRayFillWest
namespace Torus.Duplex.Pack
open Digits Ovals Mix Finset
open Fill (Scheme B C Sync width fixed mark Tail Quiet live tip colour bits low)
open scoped Classical
variable {a b d c r s m n t p q:ℕ} [Fact q.Prime] [C₀:Scheme q]


abbrev Trunk (q:ℕ) [Fact q.Prime]:={u:ZMod q // u≠0 ∧ u≠1 ∧ u≠-1}
abbrev Bank (c:ℕ):=Fin c × B

def flip (x:B):B:=1-x
theorem different (x:B):flip x≠x:=by revert x;decide +kernel

theorem flip_iff (x y:B):flip x=y ↔ x≠y:=by revert x y;decide +kernel

theorem trunk_size:Fintype.card (Trunk q)=q-3:=by
  have E:Trunk q=↥(({(0:ZMod q),1,-1}:Finset (ZMod q))ᶜ):=by
    unfold Trunk
    congr 1
    ext x
    simp
  rw [Fintype.card_congr (Equiv.cast E),Fintype.card_coe,card_compl,ZMod.card]
  simp [Loom.sign_ne C₀.odd]

inductive Tag (q c r s:ℕ) [Fact q.Prime]
  | solid (l:Fin r)
  | free (l:Fin s)
  | main (e:Bank c)
  | bar (e:Bank c)
  | rest (e:Fin c) (d:Trunk q)
deriving DecidableEq, Fintype

inductive Out (r s:ℕ)
  | solid (l:Fin r)
  | free (l:Fin s) (x:B)
deriving DecidableEq, Fintype

inductive Tone (q c r s:ℕ) [Fact q.Prime] [Scheme q]
  | solid (l:Fin r) (u:ZMod q)
  | free (l:Fin s)
  | calm (e:Bank c) (w:Quiet q)
  | focus (e:Bank c) (x:C q)
  | rest (e:Fin c) (d:Trunk q)
deriving DecidableEq, Fintype

inductive Site (q c r s:ℕ) [Fact q.Prime]
  | inside (e:Bank c) (d:ZMod q)
  | outside (o:Out r s)
deriving DecidableEq, Fintype

abbrev Node (q c r s:ℕ) [Fact q.Prime]:=Tag q c r s × B × ZMod q

def tone:Node q c r s→Tone q c r s
  | (.solid l,_,u)=>.solid l u
  | (.free l,_,_)=>.free l
  | (.main e,x,u)=>if h:live u then .focus e (if x=e.2 then mark u else 0) else .calm e (low u h)
  | (.bar e,x,u)=>.focus e (if x=e.2 then fixed q else colour u)
  | (.rest e d,_,_)=>.rest e d

def site:Node q c r s→Site q c r s
  | (.solid l,_,_)=>.outside (.solid l)
  | (.free l,x,_)=>.outside (.free l x)
  | (.main e,x,u)=>.inside e (if x=e.2 ∧ live u then 1 else 0)
  | (.bar e,x,_)=>.inside (e.1,flip x) (if x=e.2 then -1 else 1)
  | (.rest e d,x,_)=>.inside (e,flip x) d.val

def value:Node q c r s→ZMod q
  | (.main e,x,u)=>if x=e.2 ∧ live u then tip u else u^2
  | (_,_,u)=>u^2

def shade : Tone q c r s→Option B
  | .calm ..=>some 1
  | .solid .. | .free ..=>none
  | _=>some 0

def area:Site q c r s→Option (Bank c)
  | .inside e _=>some e
  | _=>none

end Torus.Duplex.Pack
