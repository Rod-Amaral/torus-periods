import TorusFiveArborCrossCorner
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Crossing
variable {u v w g h:ℤ→ℤ} {α β γ:ℤ} {i j l:ι} {S T:Finset ι} {q e:ℕ}

theorem reroute (hp:p.Prime) (U:Local (p^a) u)
    (A:Bound (p^a) 2 f V) (E:2<(pick (p^a) u f V).card):
    ∃v w,Twins (p^a) v w ∧ 2<(pick (p^a) v f V).card:=by
  obtain ⟨i,j,l,I,J,L,N,O,R⟩:=two_lt_card_iff.mp E
  have K {v:ℤ→ℤ} (X:u (f i).2≡v (f i).2 [ZMOD ↑(p^a:ℕ)])
      (Y:u (f j).2≡v (f j).2 [ZMOD ↑(p^a:ℕ)])
      (Z:u (f l).2≡v (f l).2 [ZMOD ↑(p^a:ℕ)]):2<(pick (p^a) v f V).card:=by
    obtain ⟨I₁,I₂⟩:=mem_filter.mp I
    obtain ⟨J₁,J₂⟩:=mem_filter.mp J
    obtain ⟨L₁,L₂⟩:=mem_filter.mp L
    exact two_lt_card_iff.mpr ⟨i,j,l,mem_filter.mpr ⟨I₁,I₂.trans X⟩,mem_filter.mpr ⟨J₁,J₂.trans Y⟩,
      mem_filter.mpr ⟨L₁,L₂.trans Z⟩,N,O,R⟩
  rcases through hp U (f i).2 (f j).2 (f l).2 with ⟨t,c,X,Y,Z⟩|⟨v,w,T,X,Y,Z⟩
  · exact ((K (v:=fun x=>t*x+c) X Y Z).not_ge (A t c)).elim
  exact ⟨v,w,T,K X Y Z⟩

theorem bad_cost (A:Half m n 2 f V) (U:Local m u) (G:Safe n 2 d) (W:Local n w)
    (B:2<(pick n w f (pick m u f V)).card):
    (pick m u f V).card+(d+1)≤n*2:=by
  by_contra! L
  exact B.not_ge (G _ _ _ ⟨A _ U,by omega⟩ w W)

theorem crossed (hm:0<m) (hn:0<n) (A:Half m n 2 f V) (E:Half n m 2 f V)
    (T:Twins m u v) (P:Twins n w g) (G:Safe m 2 d) (L:Safe n 2 e)
    (B:2<(pick n w f (pick m u f V)).card) (Z:(pick n g f (pick m v f V)).card≤
      (pick n w f (pick m u f V)).card):V.card+(d+1)+(e+1)≤m*n*2:=by
  have F:=corner hm hn A E T P Z
  have D:=bad_cost A T.left L P.left B
  rw [pick_comm w u] at B
  have C:=bad_cost E P.left G T.left B
  omega

theorem both (hp:p.Prime) (hq:q.Prime) (A:Half (p^a) (q^b) 2 f V)
    (E:Half (q^b) (p^a) 2 f V) (G:Safe (p^a) 2 d) (L:Safe (q^b) 2 e)
    (U:Local (p^a) u) (W:Local (q^b) w)
    (B:2<(pick (q^b) w f (pick (p^a) u f V)).card):
    V.card+(d+1)+(e+1)≤p^a*q^b*2:=by
  obtain ⟨y,z,P,Y⟩:=reroute hq W (A _ U) B
  rw [pick_comm y u] at Y
  obtain ⟨x,l,T,X⟩:=reroute hp U (E _ P.left) Y
  rw [pick_comm x y] at X
  have M:=Nat.pow_pos hp.pos (n:=a)
  have N:=Nat.pow_pos hq.pos (n:=b)
  rcases le_total (pick (q^b) z f (pick (p^a) l f V)).card
      (pick (q^b) y f (pick (p^a) x f V)).card with D|D
  · exact crossed M N A E T P G L X D
  exact crossed M N A E T.rev P.rev G L (X.trans_le D) D

end Crossing

end Torus.Projection.Energy.Fill
