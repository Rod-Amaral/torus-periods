import TorusFiveSquarePairs
namespace Torus.Sixteen
open Finset
open scoped Classical
variable {a b c r s t:H} {x y z w v:V} {d e f g:U} {i j k l:I}

theorem square (w:U→V) (hw:∀a:U, Lead 4 (w a) a)
    (pairs:∀a b c:U,a≠0→b-c=a→det (w a) (w b-w c)=0) : False:=
  impossible (hw (1,0)) (hw (0,1)) (by decide) (by decide) (by decide)
    (pairs _ _ (1,1) (by decide) (by decide))
    (pairs _ _ _ (by decide) (by decide)) (pairs _ _ _ (by decide) (by decide))

variable (B:Board)

theorem Board.full (h:∀x:U,0<B.cnt f x) (q:∀d:U,d≠0→B.pair (f+d) d) : False:=by
  choose p hp mp using fun x=>(B.on f x).mp (h x)
  let W (a:U):=B.vec (p 0) (p a)
  have step (a:U):Lead 4 (W a) a:=B.snd ((hp a).trans (hp 0).symm) (by rw [mp,mp,zero_add])
  apply square W step
  intro a b c ha eq
  have E:Lead 4 (W b-W c) a:=eq ▸ (step b).sub (step c)
  unfold W at *
  rw [B.lcut] at E ⊢
  exact B.parallel_pairs ha (hp _) (hp _) (step a) E (q a ha)

theorem Board.coplanar (h:∀x:U,∃i:I,B.top i=f ∧ B.mark i=g ∧ B.bit i=x)
    (q:∀d:U,d≠0→0<B.n (f+d)) : False:=by
  choose p hp mp bp using h
  have T (a:U) : Lead 2 (B.vec (p 0) (p a)) a:=
    B.trd ((hp a).trans (hp 0).symm) ((mp a).trans (mp 0).symm) (by rw [bp,bp,zero_add])
  choose W hw using fun a=>half (T a).even.even
  have step (a:U):Lead 4 (W a) a:=by
    have X:=T a
    rw [hw,Lead,times_mul] at X;exact X
  apply square W step
  intro a b c ha eq
  have E:Lead 4 (W b-W c) a:=eq ▸ (step b).sub (step c)
  obtain ⟨i,hi⟩:=(B.pos _).mp (q a ha)
  have L:=B.abroad (hp 0) hi
  apply coax (step a) E L
  · have R:=B.two (T a) L ha
    rwa [hw,det_left] at R
  · have P:Lead 2 (B.vec (p c) (p b)) a:=by
      rw [←B.lcut (p 0) (p c) (p b)]
      exact eq ▸ (T b).sub (T c)
    have R:=B.two P (B.abroad (hp c) hi) ha
    rw [←B.lcut (p 0) (p c) i,sub_det,vanish44 P.even (T c).even,sub_zero,
      ←B.lcut (p 0) (p c) (p b),hw,hw,←times_sub,det_left] at R
    exact R

#print axioms Board.full
#print axioms Board.coplanar

end Torus.Sixteen
