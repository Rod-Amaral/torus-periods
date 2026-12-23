import TorusFiveArborOrbitRayTwistArc
namespace Torus.Duplex.Twist
open Digits Ovals Mix Finset
open scoped Classical
variable {a b d c r m n t p:ℕ}

variable {u v w:F} {x y z:B} {e h:Fin c} {l:Fin r} {i j k:Node c r}


theorem Game.lift_pair (L:Game (.main e,0,u) (.main e,0,v) k)
    (U:live u) (V:live v):False:=by
  have D:u≠v:=fun h=>L.ne (by rw [h])
  have S:site (.main e,0,u)=Site.inside (r:=r) e 1:=by simp [site,U]
  have T:site (.main e,0,v)=Site.inside (r:=r) e 1:=by simp [site,V]
  have K:site k=.inside e 1:=(L.slot (S.trans T.symm) D).symm.trans S
  have H:=L.fine (S.trans T.symm) (S.trans K.symm)
  rcases k with ⟨t,z,w⟩
  rcases edge_at K with ⟨A,B,C⟩|⟨A,B⟩
  · change t=.main e at A
    change z=0 at B
    change live w at C
    subst t z
    have X:u≠w:=fun h=>L.g₄.ne (by rw [h])
    have Y:v≠w:=fun h=>L.g₁.ne (by rw [h])
    exact (by decide +kernel:∀u v w:F,live u → live v → live w → u≠v → u≠w → v≠w → False)
      u v w U V C D X Y
  change t=.bar e at A
  change z=1 at B
  subst t z
  simp [value,U,V] at H
  exact (by decide +kernel:∀u v w:F,u≠v → (v-u)*(w^2-6)=0 → False) u v w D H

theorem Game.bar_pair (L:Game (.bar e,1,u) (.bar e,1,v) k):False:=by
  have D:u≠v:=fun h=>L.ne (by rw [h])
  have S:site (.bar e,1,u)=Site.inside (r:=r) e 1:=by simp [site]
  have T:site (.bar e,1,v)=Site.inside (r:=r) e 1:=by simp [site]
  have K:site k=.inside e 1:=(L.slot (S.trans T.symm) D).symm.trans S
  have H:=L.fine (S.trans T.symm) (S.trans K.symm)
  rcases k with ⟨t,z,w⟩
  rcases edge_at K with ⟨A,B,C⟩|⟨A,B⟩
  · change t=.main e at A
    change z=0 at B
    change live w at C
    subst t z
    simp [value,C] at H
    have Q:=L.g₄.align e (colour u) 0 (by decide:(1:Twist.B)≠0) rfl (by simp [tone]) (by simp [tone,C])
    have E:=colour_edge w u v C D H
    simp [tone,E] at Q
  change t=.bar e at A
  change z=1 at B
  subst t z
  rcases regular u v w D H with rfl|rfl
  · exact L.g₄.ne rfl
  exact L.g₁.ne rfl

end Torus.Duplex.Twist
