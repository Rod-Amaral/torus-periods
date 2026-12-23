import TorusFiveChainGridClose
namespace Torus.Chain
open Torus.Sixteen Torus.Weave Finset

open scoped Classical
noncomputable section
variable {B:Board} {i j k:I23}

theorem split_end (A:Quad B 0 0) (C:Quad B 0 2) (D:Quad B 1 2)
    (a:B.At i 0 0) (b:B.At j 1 2) (c:B.At k 0 2) : False:=by
  have hi:i∈B.part 0 0:=a.member rfl
  have hj:j∈B.part 1 2:=b.member rfl
  have hk:k∈B.part 0 2:=c.member rfl
  obtain ⟨p,hp,ip,xp,yp⟩:=A.partner a (.inl rfl) (.inl rfl)
  obtain ⟨q,hq,kq,xq,yq⟩:=C.partner c (.inl rfl) (.inr rfl)
  obtain ⟨v,hv,jv,xv,yv⟩:=D.partner b (.inr rfl) (.inr rfl)
  obtain ⟨l,G,E⟩:=finish_agenda A C D hi hj hk hp hq hv ip kq jv xv yv
  have test:=all_paired (a:=B.key p) (e:=B.key q) (B.height_key _ 8 0 xp yp)
    (B.height_key _ 8 2 xq yq)
  obtain ⟨li,gi⟩:=fresh_soft A.neighbors hi
  obtain ⟨lj,gj⟩:=fresh_soft D.neighbors hj
  obtain ⟨lk,gk⟩:=fresh_soft C.neighbors hk
  obtain ⟨lp,gp⟩:=fresh_soft A.neighbors hp
  obtain ⟨lq,gq⟩:=fresh_soft C.neighbors hq
  have S:Seeds B false 0 l [(B.key i,soft),(B.key j,soft),(B.key k,soft),
      (B.key p,soft),(B.key q,soft)] (i::j::k::p::q::l):=by
    simp only [B.part_mem] at hi hj hk hp hq
    refine .cons li gi ?_ (.cons lj gj ?_ (.cons lk gk ?_ (.cons lp gp ?_ (.cons lq gq ?_ .nil))))
    all_goals grind
  rw [show B.key i=0 from a.key,show B.key j=65 from b.key,show B.key k=64 from c.key] at S
  exact S.impossible ⟨by simp,fun _=>A.big⟩ G test

theorem Board.mode_split (B:Board) (z:B.At i 0 0) (o:B.At j 1 2) (m:15≤B.size)
    (a:(B.part 0 0).card=4) (b:(B.part 0 2).card=4)
    (c:(B.part 1 2).card=4) (d:3≤(B.part 1 0).card) : False:=by
  obtain ⟨k,hk⟩:=card_pos.mp (by omega:0<(B.part 0 2).card)
  rw [B.part_mem] at hk
  obtain ⟨A,u,l,t,v⟩:=tune_mod z o (by decide) k 2 (by unfold Int.ModEq;omega)
  rw [hk.1.2] at v
  have n:15≤A.size:=by unfold size;rw [u.band];exact m
  have X:Quad A 0 0:=⟨n,by rwa [u.part],by rw [u.part,sub_zero,b];decide⟩
  have Y:Quad A 0 2:=⟨n,by rwa [u.part],by rw [u.part,sub_self,a];decide⟩
  have Z:Quad A 1 2:=⟨n,by rwa [u.part],by rw [u.part,sub_self];exact d⟩
  exact split_end X Y Z l t v

#print axioms Board.mode_split
end

end Torus.Chain
