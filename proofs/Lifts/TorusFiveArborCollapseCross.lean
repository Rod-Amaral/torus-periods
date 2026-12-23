import TorusFiveArborCollapseGuard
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

theorem crossed (hm:0<m) (hn:0<n) (A:Half m n 2 f V) (E:Half n m 2 f V)
    (T:Twins m u v) (P:Twins n w g) (G:Guard n m d f V) (L:Guard m n e f V)
    (B:2<(pick n w f (pick m u f V)).card) (Z:(pick n g f (pick m v f V)).card≤
      (pick n w f (pick m u f V)).card):V.card+d+e≤m*n*2:=by
  have F:=corner hm hn A E T P Z
  have D:=L _ _ T.left P.left (A _ T.left) B
  rw [pick_comm w u] at B
  have C:=G _ _ P.left T.left (E _ P.left) B
  omega

theorem both (hp:p.Prime) (hq:q.Prime) (A:Half (p^a) (q^b) 2 f V)
    (E:Half (q^b) (p^a) 2 f V) (G:Guard (q^b) (p^a) d f V) (L:Guard (p^a) (q^b) e f V)
    (U:Local (p^a) u) (W:Local (q^b) w)
    (B:2<(pick (q^b) w f (pick (p^a) u f V)).card):
    V.card+d+e≤p^a*q^b*2:=by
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

theorem limits (hp:p.Prime) (hq:q.Prime) (hr:0<r)
    (C:r.Coprime (p^a)) (D:r.Coprime (q^b)) (M:(p^a).Coprime (q^b))
    (R:Guard (r*q^b) (p^a) m f V) (S:Guard (r*p^a) (q^b) n f V) (L:d<m+n)
    (A:Half (r*p^a) (q^b) 2 f V) (E:Half (r*q^b) (p^a) 2 f V)
    (U:Local (r*(p^a*q^b)) u) (J:r*(p^a*q^b)*2≤V.card+d):
    (pick (r*(p^a*q^b)) u f V).card≤2:=by
  have K:=U.restrict (dvd_mul_right r _)
  have G:=U.restrict (dvd_mul_left (p^a*q^b) r)
  have X:=A.budget hr (Nat.pow_pos hp.pos) (Nat.pow_pos hq.pos) C K J
  rw [pick_mul (C.mul_right D) (u:=u) (v:=u) (fun _=>.refl _) (fun _=>.refl _),
    pick_mul M (u:=u) (v:=u) (fun _=>.refl _) (fun _=>.refl _)]
  by_contra! Z
  have B:=both hp hq (A.down C K) (E.down D K) (R.down D K) (S.down C K)
    (G.restrict (dvd_mul_right _ _)) (G.restrict (dvd_mul_left _ _)) Z
  omega



end Collapse


end Crossing

end Torus.Projection.Energy.Fill
