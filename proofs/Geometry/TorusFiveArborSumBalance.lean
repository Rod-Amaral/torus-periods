import TorusFiveArborSumCut
namespace Torus.Compression.Sums
open Finset
open scoped Classical Pointwise
variable {p a b k t u v w q h r m n D:ℕ} [Fact p.Prime]
variable {X Y Z:Finset (ZMod p)} {f g l:ZMod p→ℕ}

theorem average (H:0<h) (Q:t=h ∨ t=h+1) (T:t*u≤m)
    (A:t*(2*m)≤a+b+t*(k/h+u)) (B:t*(2*m)≤b+k+t*(a/h+u))
    (C:t*(2*m)≤k+a+t*(b/h+u)):
    (t+h)*m≤m+a+b+k:=by
  have K:(2*h+t)*((t+h)*m)≤(2*h+t)*m+3*h*t*(2*m-u):=by
    have U:u≤m:=by
      have P:=Nat.mul_le_mul_right u (show 1≤t by omega)
      omega
    have L:2*m-u+u=2*m:=by omega
    have N:=Nat.mul_le_mul_left h T
    have J:=congrArg (fun x=>h*t*x) L
    rcases Q with rfl|rfl <;>nlinarith
  have V:3*h*t*(2*m-u)≤(2*h+t)*(a+b+k):=by
    have D:=Nat.mul_le_mul_left h (Nat.add_le_add (Nat.add_le_add A B) C)
    have E:=Nat.mul_le_mul_left t (Nat.add_le_add
      (Nat.add_le_add (Nat.mul_div_le a h) (Nat.mul_div_le b h)) (Nat.mul_div_le k h))
    have L:2*m-u+u=2*m:=by
      have P:=Nat.mul_le_mul_right u (show 1≤t by omega)
      omega
    have J:=congrArg (fun x=>h*t*x) L
    nlinarith
  apply Nat.le_of_mul_le_mul_left _ (show 0<2*h+t by omega)
  nlinarith

theorem Cost.balanced (J:Cost X Y Z f g l m u) (M:p*u≤m)
    (A:Y.card+Z.card<X.card+p) (B:Z.card+X.card<Y.card+p)
    (C:X.card+Y.card<Z.card+p) (P:p+1<X.card+Y.card+Z.card):
    (X.card+Y.card+Z.card)*m≤(p+1)*m+(∑x∈X,f x)+(∑y∈Y,g y)+(∑z∈Z,l z):=by
  let h:=(X.card+Y.card+Z.card-p)/2
  let t:=X.card+Y.card+Z.card-p-h
  have H:0<h:=by omega
  have D:X.card+Y.card+Z.card=t+h+p:=by omega
  have U:=card_le_univ X
  rw [ZMod.card] at U
  have K:=average H (t:=t) (by omega)
    ((Nat.mul_le_mul_right u (show t≤p by omega)).trans M)
    (J.cut H (by omega) (by omega) (by omega) D.ge)
    (J.turn.cut H (by omega) (by omega) (by omega) (by omega))
    (J.turn.turn.cut H (by omega) (by omega) (by omega) (by omega))
  rw [D]
  nlinarith

#print axioms Cost.balanced

end Torus.Compression.Sums
