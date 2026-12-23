import TorusFiveTwinGridFace
namespace Torus.Weave
open Torus.Sixteen Finset

variable {m:ℕ} {u v w d e f g:U} {B:Plate m} {A:Plate 19} {c:F}

theorem order_pair (B:Plate m) (t:F) : ∃u:U,u.1=t ∧ B.n (u+X)≤B.n u:=by
  rcases le_total (B.n ((t,0)+X)) (B.n (t,0)) with h|h
  · exact ⟨(t,0),rfl,h⟩
  exact ⟨(t,0)+X,by simp [X],by rw [back];exact h⟩

theorem walk (p:u.1≠v.1) : ∃e f:U,Ax X e f ∧ u+e=v ∧ u+f=v+X:=by
  have E:∀a b:U,a.1≠b.1→Ax X (b-a) (b+X-a):=by decide +kernel
  exact ⟨_,_,E _ _ p,add_sub_cancel _ _,add_sub_cancel _ _⟩

variable (M:Match A B c)
include M in
theorem Match.steps (t:F) (L:Short B) (lo:5≤m) (k:Ax d Y g) (big:m≤2*A.n (t,c))
    (up:A.n (t,c)≤8) : FitsSide A (t,c) d g m:=by
  obtain ⟨u,hu,h⟩:=order_pair B t
  obtain ⟨v,hv,b⟩:=order_pair B (t+1)
  obtain ⟨e,f,ax,j,r⟩:=walk (show u.1≠v.1 by rw [hu,hv];simp)
  have E:base c u=(t,c):=Prod.ext hu rfl
  rw [←E] at big up ⊢
  exact M.realize L lo ax k h (by rwa [j,r]) big up

include M in
theorem Match.largest : ∃t:F, m≤2*A.n (t,c):=by
  have E:=B.all (by decide:Ax X Y Z) 0
  have L:=M.n 0
  have R:=M.n Y
  rw [zero_add,zero_add,zero_add] at E
  rw [zero_add] at L
  rw [show Y+X=Z by decide] at R
  change A.n (0,c)=B.n 0+B.n X at L
  change A.n (1,c)=B.n Y+B.n Z at R
  by_cases p:m≤2*A.n (0,c)
  · exact ⟨0,p⟩
  exact ⟨1,by omega⟩

theorem long_le (L:Long A) (p:u.2≠v.2) (pos:0<A.n v) : A.n u≤8:=by
  obtain ⟨i,hi⟩:=(A.pos _).mp pos
  have h:(u-v).2=1:=(by decide +kernel:∀u v:U,u.2≠v.2→(u-v).2=1) _ _ p
  have E:=A.light i (dn h) (L.all _ h)
  rw [hi,add_sub_cancel,L.max _ h] at E
  omega

theorem clash {l:ℕ} (a:10≤l) (b:l≤14) (L:Long A) (ne:u.2≠v.2)
    (h:∀d e:U,Ax d Y e→FitsSide A u d e l)
    (k:∀d e:U,Ax d Y e→FitsSide A v d e (19-l)) : False:=by
  let d:=v-u
  let e:=v+Y-u
  have M:Ax d Y e ∧ d.2=1 ∧ e.2=1:=
    (by decide +kernel:∀u v:U,u.2≠v.2→Ax (v-u) Y (v+Y-u) ∧ (v-u).2=1 ∧ (v+Y-u).2=1) _ _ ne
  obtain ⟨P,Q,f,⟨p,hp⟩,⟨q,hq⟩⟩:=h d e M.1
  obtain ⟨R,S,g,⟨r,hr⟩,⟨s,hs⟩⟩:=k d e M.1
  exact no_fit a b f g (fit L M.1 M.2.1 M.2.2 hp hq
    (r:=r) (by rw [show u+d=v by exact add_sub_cancel _ _];exact hr)
    (s:=s) (by rw [show u+e=v+Y by exact add_sub_cancel _ _];exact hs))

#print axioms clash

end Torus.Weave
