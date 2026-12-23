import TorusFiveSquarePairs
namespace Torus.Sixteen
open Finset
open scoped Classical
variable {a b c r s t:H} {x y z w v:V} {d e f g:U} {i j k l:I}

variable (B:Board) {a b u:U}

theorem Board.skew (hd:d≠0) (he:e≠0) (hu:u≠0) (ne:e≠d) (nu:u≠d)
    (h:B.dbl f g e) (l:0<B.cnt f (g+d)) (o:B.dbl (f+d) a u) : False:=by
  obtain ⟨i,j,hi,hj,mi,mj,q⟩:=h
  obtain ⟨k,hk,mk⟩:=(B.on _ _).mp l
  obtain ⟨r,s,hr,hs,mr,ms,p⟩:=o
  have E:=B.trd (hj.trans hi.symm) (mj.trans mi.symm) q
  have R:=B.trd (hs.trans hr.symm) (ms.trans mr.symm) p
  have W:=B.snd (hk.trans hi.symm) (show B.mark k=B.mark i+d by rw [mi,mk])
  have W':=B.snd (hk.trans hj.symm) (show B.mark k=B.mark j+d by rw [mj,mk])
  apply twisted W E R (B.abroad hi hr) hd he hu ne nu (B.four W (B.abroad hi hr) hd hd)
  · rw [B.cat];exact B.four W (B.abroad hi hs) hd hd
  · rw [B.lcut,B.lcut];exact B.four W' (B.abroad hj hr) hd hd
  rw [B.cat,B.lcut,B.lcut];exact B.four W' (B.abroad hj hs) hd hd

theorem Board.stitch (hd:d≠0) (he:e≠0) (ne:e≠d)
    (h:B.dbl f g e) (p:B.dbl f (g+d) e) : B.thin (f+d) d:=by
  obtain ⟨i,j,hi,hj,mi,mj,q⟩:=h
  obtain ⟨k,l,hk,hl,mk,ml,r⟩:=p
  have E:=B.trd (hj.trans hi.symm) (mj.trans mi.symm) q
  have R:=B.trd (hl.trans hk.symm) (ml.trans mk.symm) r
  have W:=B.snd (hk.trans hi.symm) (show B.mark k=B.mark i+d by rw [mi,mk])
  have W':=B.snd (hk.trans hj.symm) (show B.mark k=B.mark j+d by rw [mj,mk])
  have Y:=B.snd (hl.trans hi.symm) (show B.mark l=B.mark i+d by rw [mi,ml])
  have Y':=B.snd (hl.trans hj.symm) (show B.mark l=B.mark j+d by rw [mj,ml])
  have step (t:I) (ht:B.top t=f+d) : 2*det (B.vec i k) (B.vec i t)=
      det (B.vec i j) (B.vec i t)+det (B.vec k l) (B.vec i t):=by
    apply lace W E R (B.abroad hi ht) hd he ne (B.four W (B.abroad hi ht) hd hd)
    · rw [B.cat];exact B.four Y (B.abroad hi ht) hd hd
    · rw [B.lcut,B.lcut];exact B.four W' (B.abroad hj ht) hd hd
    rw [B.cat,B.lcut,B.lcut];exact B.four Y' (B.abroad hj ht) hd hd
  rintro a ha ⟨m,n,hm,hn,mn⟩
  have T:=fold E R (B.abroad hi hn) (B.abroad hi hm) (step n hn) (step m hm)
  by_contra N
  rw [B.lcut,cross44 W (B.snd (hn.trans hm.symm) mn) hd ha (Ne.symm N)] at T
  exact (by decide:(8:H)≠0) T

#print axioms Board.skew
#print axioms Board.stitch

end Torus.Sixteen
