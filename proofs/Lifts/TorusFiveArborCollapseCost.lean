import TorusFiveArborCollapsePair
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Crossing
variable {u v w g h:ℤ→ℤ} {α β γ:ℤ} {i j l:ι} {S T:Finset ι} {q e:ℕ}

open Genuine

namespace Collapse

noncomputable def bad (m p a:ℕ) (f:ι→Point) (V:Finset ι) (t:ℤ) [NeZero m] :=
  (univ:Finset (ZMod m)).filter fun c=>collision p a f (pick m (fun y=>t*y+c.val) f V)

theorem count [NeZero m] (hp:p.Prime) (ha:2≤a) (D:d<edge p a)
    (hm:0<m) (co:m.Coprime (p^a)) (hn:0<n)
    (H:Cap (m*p^a) n f) (J:2*(m*p^a)≤V.card+d) (t:ℤ):
    (bad m p a f V t).card*(2*p^a-tau (p^a) (n/p))≤d:=by
  let e:=2*p^a-tau (p^a) (n/p)
  let W:=fun c:ZMod m=>pick m (fun y=>t*y+c.val) f V
  have B (c:ZMod m):(W c).card+(if c∈bad m p a f V t then e else 0)≤p^a*2:=by
    split
    next C=>
      have R:(W c).card≤tau (p^a) (n/p):=(slice hp ha D hm co hn H J (mem_filter.mp C).2).2
      have:=tau_bound (p^a) (n/p)
      unfold e
      omega
    rw [add_zero]
    exact bound_sum (Nat.pow_pos hp.pos)
      ((cap_bound (Nat.mul_pos hm (Nat.pow_pos hp.pos)) H).reduce co _ _)
  have L:=sum_le_sum (s:=univ) (fun i _=>B i)
  unfold W at L
  rw [sum_add_distrib,translate_sum f V (fun y=>t*y),←sum_filter,
    filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,sum_const,card_univ,ZMod.card,
    smul_eq_mul,←mul_assoc,mul_comm _ 2] at L
  exact Nat.le_of_add_le_add_left (L.trans J)

theorem two_hit (U:Local m u) (I:i∈pick m u f V) (K:j∈pick m u f V):
    ∃t c,Pass m t c (f i) ∧ Pass m t c (f j):=by
  obtain ⟨t,c,A,B⟩:=line_two U (f i).2 (f j).2
  exact ⟨t,c,((mem_filter.mp I).2.trans A),((mem_filter.mp K).2.trans B)⟩

theorem cost_pair (hp:p.Prime) (ha:2≤a) (D:d<edge p a)
    (hm:0<m) (co:m.Coprime (p^a)) (hn:0<n)
    (H:Cap (m*p^a) n f) (J:2*(m*p^a)≤V.card+d) (U:Local m u) (W:Local (p^a) w)
    (I:i∈pick (p^a) w f (pick m u f V)) (K:j∈pick (p^a) w f (pick m u f V))
    (N:i≠j) (E:Near.digit p f i=Near.digit p f j):
    p∣n ∧ 2*p^a≤tau (p^a) (n/p)+d:=by
  obtain ⟨t,c,P,Q⟩:=two_hit U (mem_filter.mp I).1 (mem_filter.mp K).1
  have C:collision p a f (pick m (fun y=>t*y+c) f V):=
    ⟨i,mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp I).1).1,P⟩,
     j,mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp K).1).1,Q⟩,N,E,two_hit W I K⟩
  have S:=slice hp ha D hm co hn H J C
  have A:Abundant (m*p^a) 2 d f V:=⟨cap_bound (Nat.mul_pos hm (Nat.pow_pos hp.pos)) H,
    by rwa [mul_comm _ 2]⟩
  have L:=(A.reduce hm (Nat.pow_pos hp.pos) co t c).2
  exact ⟨S.1,by omega⟩

end Collapse


end Crossing

end Torus.Projection.Energy.Fill
