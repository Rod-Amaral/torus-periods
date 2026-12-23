import TorusFiveArborCollapseShared
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Crossing
variable {u v w g h:ℤ→ℤ} {α β γ:ℤ} {i j l:ι} {S T:Finset ι} {q e:ℕ}

open Genuine

namespace Collapse

open Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.PrimeBudget
variable {h j₀ k₀:ℕ}

def Guard (m r e:ℕ) (f:ι→Point) (V:Finset ι):Prop:=
  ∀u w,Local m u → Local r w → Bound r 2 f (pick m u f V) →
    2<(pick r w f (pick m u f V)).card → (pick m u f V).card+e≤r*2

theorem Guard.down (H:Guard (r*m) n e f V) (co:r.Coprime m) (U:Local r u):
    Guard m n e f (pick r u f V):=by
  intro v g T G
  obtain ⟨w,W,E⟩:=Rigid.merge (f:=f) (V:=V) co U T
  rw [←E]
  exact H w g W G

theorem basic (K:Safe r 2 d):Guard m r (d+1) f V:=by
  intro u w _ W B Z
  by_contra! L
  exact Z.not_ge (K _ _ _ ⟨B,by omega⟩ w W)

def excess (n p a:ℕ):=n.factorization p+(if p=2 then 1 else 0)-2*a

def price (n p a:ℕ):=max (loss p+1) (edge p (a-excess n p a))

theorem price_guard (hp:p.Prime) (ha:0<a) (D:p^a=2 ∨ d<edge p a)
    (hm:0<m) (co:m.Coprime (p^a)) (hn:0<n)
    (H:Cap (m*p^a) n f) (J:2*(m*p^a)≤V.card+d):Guard m (p^a) (price n p a) f V:=by
  intro u w U W A B
  have K:=(basic (m:=m) (f:=f) (V:=V) (at_power_loss hp a)) u w U W A B
  unfold price
  suffices M:(pick m u f V).card+edge p (a-excess n p a)≤p^a*2 by omega
  let k:=a-excess n p a
  by_cases L:2≤k
  · have R:2≤a:=by unfold k at L;omega
    have X:d<edge p a:=D.resolve_left (by
      have:=Nat.pow_le_pow_right hp.pos R
      have:=Nat.pow_le_pow_left hp.two_le 2
      omega)
    have G:k+excess n p a=a:=by unfold k at *;omega
    by_contra! M
    have T:=show 2*p^(k+excess n p a)≤(pick m u f V).card+(edge p k-1) by
      rw [G];unfold k;omega
    have Y:Bound (p^(k+excess n p a)) 2 f (pick m u f V):=by rwa [G]
    have F:Joint (p^(k+excess n p a)) f (pick (p^a) w f (pick m u f V)):=by
      rw [G];exact joint_pick W
    obtain ⟨i,j,_,I,Z,_,N,_,_⟩:=two_lt_card_iff.mp B
    have O:0<edge p k:=by have:=K;unfold k at *;omega
    have P:=shared hp L (Nat.sub_lt O (by decide:0<1)) Y T B (filter_subset _ _) F i I j Z
    have E:=precision hp R X hm co hn H J U W I Z N P
    unfold excess at E;omega
  have R:k=0 ∨ k=1:=by omega
  change _+edge p k≤_
  rcases R with Y|Y
  · rw [Y,show edge p 0=0 by simp [edge,Offset.Pool.Full.Threshold.boundary]]
    omega
  rw [Y,edge_one]
  unfold loss at K
  omega

end Collapse


end Crossing

end Torus.Projection.Energy.Fill
