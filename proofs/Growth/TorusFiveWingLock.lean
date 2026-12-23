import TorusFiveWingJam
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

variable {R S:K→ℕ}

def picture (a b c:Letter) (s t v:K) : Map':=fun j u=>
  if j=0 then form a (u-s) else if j=1 then form b (u-t) else form c (u-v)

set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 8192
theorem stop_case : ∀a b c:Letter,∀s t v:K,key (kind a) (kind b) (kind c)=112→
    space (picture a b c s t v) 0 0→∃u:K,span (picture a b c s t v) u=4 ∧
        key (next (picture a b c s t v) 0 0 0 u) (next (picture a b c s t v) 0 0 1 u)
          (next (picture a b c s t v) 0 0 2 u)=112:=by decide +kernel

theorem as_picture (A:Profile M 0 a) (B:Profile M 1 b) (C:Profile M 2 c):
    ∃s t v:K,M=picture a b c s t v:=by
  obtain ⟨s,S⟩:=A
  obtain ⟨t,T⟩:=B
  obtain ⟨v,V⟩:=C
  refine ⟨s,t,v,?_⟩
  funext j u
  rcases digits j with rfl|rfl|rfl <;>
    simp [picture,S,T,V,show (2:K)≠0 by decide,show (2:K)≠1 by decide]

theorem stop (H:Cells M R) (N:narrow R) (L:space M 0 0):
    ∃u:K,span M u=4 ∧ narrow (shapes M 0 0 u):=by
  obtain ⟨a,b,c,A,B,C,rfl⟩:=H.names
  obtain ⟨s,t,v,rfl⟩:=as_picture A B C
  exact stop_case a b c s t v N L

theorem final_row (cap:FitsSlots 3 4 4 z) (H:Cells (arr z h i p 3) R) (N:narrow R)
    (A:outside z h i p 3 1=27) (B:outside z h i p 3 2=27) :
    ∃u:K,tag z h i p 5 u=4 ∧ ∃S,Cells (arr z h i (augment p 5 u) 4) S ∧ narrow S:=by
  have U:left z h i p 3 1=0:=by unfold left;omega
  have V:left z h i p 3 2=0:=by unfold left;omega
  have L:=allowed cap h i p (by decide:3≤4)
  rw [U,V] at L
  obtain ⟨u,T,P⟩:=stop H N L
  obtain ⟨S,E⟩:=pack cap h i (addDigit p 3 u) (by decide:3≤4)
  have F:Refines (shapes (arr z h i p 3) 0 0 u) S:=by
    suffices D:Refines (shapes (arr z h i p 3) (left z h i p 3 1) (left z h i p 3 2) u) S by
      rwa [U,V] at D
    intro j
    have D:arr z h i p 3 j u≤3:=(card_le_univ _).trans (ZMod.card 3).le
    obtain ⟨a,X,K'⟩:=E j
    refine ⟨small _ _ D,E.rows j,?_⟩
    rw [K']
    exact Envelope.picks _ _ _ (priced (d:=3) (p:=p) cap (by decide) X) D
  rw [col_count] at T
  exact ⟨u,T,S,E,narrow_of F P⟩

#print axioms final_row

end Torus.Pencil.Fuse.Wing
