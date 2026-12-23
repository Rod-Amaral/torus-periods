import TorusFiveTwinGridStrips
namespace Torus.Weave
open Torus.Sixteen Finset

open scoped Classical
variable {m:ℕ} {a b:H} {x y z:V} {d e f g u v w:U} {i j k l:Fin m}

theorem altXZ (hd:d.2=1) : d=X ∨ d=Z:=
  (by decide +kernel:∀d:U,d.2=1→d=X ∨ d=Z) d hd
theorem notY (hd:d.2=1) : Y≠d:=(by decide +kernel:∀d:U,d.2=1→Y≠d) d hd
theorem dn (hd:d.2=1) : d≠0:=(by decide +kernel:∀d:U,d.2=1→d≠0) d hd
theorem cross18 (h:Lead 1 x d) (k:Lead 8 y e) (l:d≠0) (r:e≠0) (ne:d≠e) :
    Sixteen.det x y=8:=by
  obtain ⟨v,rfl⟩:=half h.even.even.even
  rw [Lead,times_mul] at h
  rw [Sixteen.det_left]
  exact cross28 h k l r ne

theorem final_pair (h:Lead 4 x d) (t:Lead 1 y Y) (q:Lead 8 z d) (hd:d.2=1)
    (p:Sixteen.det x z≠0) (r:Sixteen.det (x-y) (z-y)≠0) :
    2*Sixteen.det x z=8:=by
  rw [det_sub,sub_det,sub_det,det_self,show Sixteen.det x y=0 by rw [det_flip,vanish28 t.even h.even,neg_zero],
    cross18 t q (by decide) (dn hd) (notY hd)] at r
  exact (by decide +kernel:∀a:H,4*a=0→a≠0→a-0-(8-0)≠0→2*a=8) _ (kill4 h q) p r

variable (B:Plate m)
def Plate.twins (f g:U) := ∃i j:Fin m, i≠j ∧ B.top i=f ∧ B.top j=f ∧
  B.mark i=g ∧ B.mark j=g ∧ B.bit i=B.bit j

theorem Plate.twin_line (L:Long B) (h:0<B.n (f+X)) (k:0<B.n (f+Z))
    (p:B.top j=B.top i) (q:B.mark j=B.mark i) (r:B.bit j=B.bit i)
    (u:B.top i=f) (ne:i≠j) : Lead 1 (B.vec i j) Y:=by
  have E:=fourth (B.trd p q (show B.bit j=B.bit i+0 by simpa using r))
  generalize digit 8 (B.z j)-digit 8 (B.z i)=d at E
  have nd:d≠0:=by
    rintro rfl;exact ne (B.inj (sub_eq_zero.mp (score_zero E)).symm)
  by_cases a:d.2=1
  · have K:=B.room i nd (L.all _ a) j p q 8 (.inl ne) (score8 E nd)
    rw [u,L.max _ a] at K
    rcases altXZ a with rfl|rfl <;> omega
  have de:d=Y:=(by decide +kernel:∀d:U,d≠0→d.2≠1→d=Y) _ nd a
  exact de ▸ E

theorem Plate.last_thin (L:Long B) (h:0<B.n (u+X)) (k:0<B.n (u+Z))
    (hd:d.2=1) (p:B.twins u v) (l:0<B.cnt u (v+d)) : B.thin (u+d) d:=by
  obtain ⟨i,j,ne,hi,hj,mi,mj,q⟩:=p
  obtain ⟨r,hr,mr⟩:=(B.on _ _).mp l
  have W:=B.snd (hr.trans hi.symm) (show B.mark r=B.mark i+d by rw [mi,mr])
  have W':=B.snd (hr.trans hj.symm) (show B.mark r=B.mark j+d by rw [mj,mr])
  have HT:=B.twin_line L h k (hj.trans hi.symm) (mj.trans mi.symm) q.symm hi ne
  have step (s:Fin m) (hs:B.top s=u+d) : 2*Sixteen.det (B.vec i r) (B.vec i s)=8:=by
    apply final_pair W HT (B.abroad hi hs) hd
      (B.four (L.all _ hd) W (B.abroad hi hs) (dn hd) (dn hd))
    rw [B.lcut,B.lcut]
    exact B.four (L.all _ hd) W' (B.abroad hj hs) (dn hd) (dn hd)
  rintro a ha ⟨b,c,hb,hc,bc⟩
  have K:2*Sixteen.det (B.vec i r) (B.vec b c)=0:=by
    rw [←B.lcut i b c,sub_det,mul_sub,step c hc,step b hb,sub_self]
  by_contra N
  rw [cross44 W (B.snd (hc.trans hb.symm) bc) (dn hd) ha (Ne.symm N)] at K
  exact (by decide:(8:H)≠0) K

#print axioms Plate.last_thin

end Torus.Weave
