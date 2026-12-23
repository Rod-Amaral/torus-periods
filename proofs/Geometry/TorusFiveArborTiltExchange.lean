import TorusFiveArborTiltPowerEvery
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Energy

theorem translate_sum [NeZero m] (f:ι→Point) (V:Finset ι) (u:ℤ→ℤ):
    (∑c:ZMod m,(pick m (fun y=>u y+c.val) f V).card)=V.card:=by
  let v:ι→ZMod m:=fun i=>(f i).1-u (f i).2
  have E (c:ZMod m):pick m (fun y=>u y+c.val) f V=V.filter fun i=>v i=c:=by
    ext i
    simp only [pick,mem_filter,v,←ZMod.intCast_eq_intCast_iff,Int.cast_add,
      Int.cast_natCast,ZMod.natCast_zmod_val,sub_eq_iff_eq_add']
  simp_rw [E]
  rw [sum_card_fiberwise_eq_card_filter V univ v]
  simp

theorem lower_bound (hm:0<m) (u:ℤ→ℤ)
    (size:m*k≤V.card+d) (B:∀c:ℤ,(pick m (fun y=>u y+c) f V).card≤k):
    k≤(pick m u f V).card+d:=by
  let _:NeZero m:=⟨hm.ne'⟩
  let q (c:ZMod m):=(pick m (fun y=>u y+c.val) f V).card
  have E:(∑_c:ZMod m,k)≤(∑c,q c)+d:=by
    simp only [q,translate_sum,sum_const,card_univ,ZMod.card,smul_eq_mul]
    exact size
  have W:=deficit q (fun _=>k) (fun c=>B c.val) E 0
  simpa [q] using W

theorem Bound.reduce (co:m.Coprime n) (H:Bound (m*n) k f V) (t c:ℤ):
    Bound n k f (pick m (fun y=>t*y+c) f V):=by
  intro l b
  obtain ⟨z,T,C,L,B⟩:=glue (r:=m) (s:=m) (u:=n) (v:=n)
    ((co.mul_right co).mul_left (co.mul_right co)) (t,c) (l,b)
  rw [←pick_mul (w:=fun y=>z.1*y+z.2) co (fun y=>(T.mul_right y).add C)
    (fun y=>(L.mul_right y).add B)]
  exact H z.1 z.2

theorem Abundant.reduce (hm:0<m) (hn:0<n) (co:m.Coprime n) (H:Abundant (m*n) k d f V)
    (t c:ℤ):Abundant n k d f (pick m (fun y=>t*y+c) f V):=by
  refine ⟨H.1.reduce co t c,lower_bound hm _ (by rw [←mul_assoc];exact H.2) ?_⟩
  intro b
  simp only [add_assoc]
  exact bound_sum hn (H.1.reduce co t (c+b))

theorem Abundant.replace [Fact p.Prime] (hm:0<m) (co:m.Coprime (p^a))
    (small:d*d<p) (H:Abundant (m*p^a) k d f V)
    {u:ℤ→ℤ} (U:Compatible p a u):Abundant m k d f (pick (p^a) u f V):=by
  have P:=Nat.pow_pos (Fact.out (p:=p.Prime)).pos (n:=a)
  have J (v:ℤ→ℤ) (C:Compatible p a v):Bound m k f (pick (p^a) v f V):=by
    intro t c
    rw [pick_comm]
    exact power_every small (H.reduce hm P co t c) C
  refine ⟨J u U,lower_bound P _ (by rw [←mul_assoc,mul_comm (p^a)];exact H.2) ?_⟩
  intro b
  exact bound_sum hm (J _ (fun j hj x y xy=>(U j hj x y xy).add_right b))

#print axioms Abundant.replace

end Energy

end Torus.Projection
