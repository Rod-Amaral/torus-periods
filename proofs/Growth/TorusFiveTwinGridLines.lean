import TorusFiveTwinGridRoom
namespace Torus.Weave
open Torus.Sixteen Finset

open scoped Classical
variable {m:ℕ} {a b:H} {x y z:V} {d e f g u v w:U} {i j k l:Fin m}

variable (B:Plate m)
theorem Plate.four (ok:B.useDir e) (h:Lead 4 (B.vec i j) d) (q:Lead 8 (B.vec i k) e)
    (hd:d≠0) (he:e≠0) : Sixteen.det (B.vec i j) (B.vec i k)≠0:=
  B.outside ok (B.ne h hd) q he h.even

theorem Plate.two (ok:B.useDir d) (h:Lead 2 (B.vec i j) d) (q:Lead 8 (B.vec i k) d)
    (hd:d≠0) : Sixteen.det (B.vec i j) (B.vec i k)=8:=
  eight h q (B.outside ok (B.ne h hd) q hd h.even.even)

theorem Plate.par (ok:B.useDir d) (h:Lead 4 (B.vec i j) d) (v:Lead 4 (B.vec k l) d)
    (q:Lead 8 (B.vec i k) d) (hd:d≠0) : Sixteen.det (B.vec i j) (B.vec k l)=0:=by
  have s:Lead 8 (B.vec i l) d:=by
    rw [←B.lcut k i l]
    have t:=v.even.sub q.rev
    rw [zero_sub,minus] at t; exact t
  have r:Lead 8 (B.vec j k) d:=by
    rw [←B.lcut i j k]
    simpa only [sub_zero] using q.sub h.even
  apply force h v q (B.four ok h q hd hd)
  · rw [B.cat];exact B.four ok h s hd hd
  · have t:=B.four ok v q.rev hd hd
    rw [show B.vec k i= -B.vec i k by unfold vec;abel,
      show Sixteen.det (B.vec k l) (-B.vec i k)= -Sixteen.det (B.vec k l) (B.vec i k) by simp [Sixteen.det];ring] at t
    simpa only [neg_ne_zero] using t
  · rw [B.lcut]
    have t:=B.four ok v r.rev hd hd
    rw [show B.vec k j= -B.vec j k by unfold vec;abel,
      show Sixteen.det (B.vec k l) (-B.vec j k)= -Sixteen.det (B.vec k l) (B.vec j k) by simp [Sixteen.det];ring] at t
    simpa only [neg_ne_zero] using t

theorem Plate.parallel_pairs (ok:B.useDir d) (hd:d≠0) (hi:B.top i=f) (hk:B.top k=f)
    (h:Lead 4 (B.vec i j) d) (v:Lead 4 (B.vec k l) d)
    (p:B.pair (f+d) d) : Sixteen.det (B.vec i j) (B.vec k l)=0:=by
  obtain ⟨a,b,ha,hb,hc⟩:=p
  have w:=B.snd (hb.trans ha.symm) hc
  exact force_twice h v w (B.par ok h w (B.abroad hi ha) hd) (B.par ok v w (B.abroad hk ha) hd)

theorem Plate.narrow (ok:B.useDir d) (hd:d≠0) (a:B.dbl f g d) : B.thin (f+d) d:=by
  obtain ⟨i,j,hi,hj,mi,mj,l⟩:=a
  have h:=B.trd (hj.trans hi.symm) (mj.trans mi.symm) l
  rintro e he ⟨k,t,hk,ht,mt⟩
  have eq:=B.two ok h (B.abroad hi hk) hd
  have eq':=B.two ok h (B.abroad hi ht) hd
  have A:Sixteen.det (B.vec i j) (B.vec k t)=0:=by
    rw [←B.lcut i k t,sub_det,eq,eq',sub_self]
  by_contra ne
  have U:=cross42 (B.snd (ht.trans hk.symm) mt) h he hd ne
  rw [det_flip,A,neg_zero] at U
  exact (by decide:(0:H)≠8) U



theorem Plate.skew {a:U} (ok:B.useDir d) (hd:d≠0) (he:e≠0) (hu:u≠0) (ne:e≠d) (nu:u≠d)
    (h:B.dbl f g e) (l:0<B.cnt f (g+d)) (o:B.dbl (f+d) a u) : False:=by
  obtain ⟨i,j,hi,hj,mi,mj,q⟩:=h
  obtain ⟨k,hk,mk⟩:=(B.on _ _).mp l
  obtain ⟨r,s,hr,hs,mr,ms,p⟩:=o
  have E:=B.trd (hj.trans hi.symm) (mj.trans mi.symm) q
  have R:=B.trd (hs.trans hr.symm) (ms.trans mr.symm) p
  have W:=B.snd (hk.trans hi.symm) (show B.mark k=B.mark i+d by rw [mi,mk])
  have W':=B.snd (hk.trans hj.symm) (show B.mark k=B.mark j+d by rw [mj,mk])
  apply twisted W E R (B.abroad hi hr) hd he hu ne nu (B.four ok W (B.abroad hi hr) hd hd)
  · rw [B.cat];exact B.four ok W (B.abroad hi hs) hd hd
  · rw [B.lcut,B.lcut];exact B.four ok W' (B.abroad hj hr) hd hd
  rw [B.cat,B.lcut,B.lcut];exact B.four ok W' (B.abroad hj hs) hd hd

theorem Plate.stitch (ok:B.useDir d) (hd:d≠0) (he:e≠0) (ne:e≠d)
    (h:B.dbl f g e) (p:B.dbl f (g+d) e) : B.thin (f+d) d:=by
  obtain ⟨i,j,hi,hj,mi,mj,q⟩:=h
  obtain ⟨k,l,hk,hl,mk,ml,r⟩:=p
  have E:=B.trd (hj.trans hi.symm) (mj.trans mi.symm) q
  have R:=B.trd (hl.trans hk.symm) (ml.trans mk.symm) r
  have W:=B.snd (hk.trans hi.symm) (show B.mark k=B.mark i+d by rw [mi,mk])
  have W':=B.snd (hk.trans hj.symm) (show B.mark k=B.mark j+d by rw [mj,mk])
  have Y:=B.snd (hl.trans hi.symm) (show B.mark l=B.mark i+d by rw [mi,ml])
  have Y':=B.snd (hl.trans hj.symm) (show B.mark l=B.mark j+d by rw [mj,ml])
  have step (t:Fin m) (ht:B.top t=f+d) : 2*Sixteen.det (B.vec i k) (B.vec i t)=
      Sixteen.det (B.vec i j) (B.vec i t)+Sixteen.det (B.vec k l) (B.vec i t):=by
    apply lace W E R (B.abroad hi ht) hd he ne (B.four ok W (B.abroad hi ht) hd hd)
    · rw [B.cat];exact B.four ok Y (B.abroad hi ht) hd hd
    · rw [B.lcut,B.lcut];exact B.four ok W' (B.abroad hj ht) hd hd
    rw [B.cat,B.lcut,B.lcut];exact B.four ok Y' (B.abroad hj ht) hd hd
  rintro a ha ⟨m,n,hm,hn,mn⟩
  have T:=fold E R (B.abroad hi hn) (B.abroad hi hm) (step n hn) (step m hm)
  by_contra N
  rw [B.lcut,cross44 W (B.snd (hn.trans hm.symm) mn) hd ha (Ne.symm N)] at T
  exact (by decide:(8:H)≠0) T


theorem Plate.permit (ok:B.useDir d) (h:B.dbl f g d) (hd:d≠0) :
    B.thin (f+d) d ∧ B.n (f+d)+2*B.cnt f (g+d)+4≤B.bound d:=by
  refine ⟨B.narrow ok hd h,?_⟩
  obtain ⟨i,j,hi,hj,mi,mj,q⟩:=h
  have E:=B.tight (hj.trans hi.symm) (mj.trans mi.symm) q hd ok
  rwa [hi,mi] at E

theorem Plate.ban (ok:B.useDir d) (hd:d≠0) (he:e≠0) (ne:e≠d)
    (h:B.dbl f g e) (l:0<B.cnt f (g+d)) : ¬B.pair (f+d) d:=by
  obtain ⟨i,j,hi,hj,mi,mj,q⟩:=h
  obtain ⟨k,hk,mk⟩:=(B.on _ _).mp l
  rintro ⟨r,s,hr,hs,p⟩
  have E:=B.trd (hj.trans hi.symm) (mj.trans mi.symm) q
  have R:=B.snd (hs.trans hr.symm) p
  have W:=B.snd (hk.trans hi.symm) (show B.mark k=B.mark i+d by rw [mi,mk])
  have W':=B.snd (hk.trans hj.symm) (show B.mark k=B.mark j+d by rw [mj,mk])
  have a:=B.par ok W R (B.abroad hi hr) hd
  have b:=B.par ok W' R (B.abroad hj hr) hd
  rw [←B.lcut i j k,det_sub,a,det_flip (B.vec i j),cross42 R E hd he ne.symm] at b
  exact (by decide:(0:H)- -8≠0) b

#print axioms Plate.ban
#print axioms Plate.stitch

end Torus.Weave
