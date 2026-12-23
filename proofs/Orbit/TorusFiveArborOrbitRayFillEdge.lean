import TorusFiveArborOrbitRayFillArc
namespace Torus.Duplex.Fill
open Digits Ovals Mix Finset
open scoped Classical
variable {a b d c r m n t p q:ℕ} [Fact q.Prime] [C₀:Scheme q]

variable {u v w:ZMod q} {x y z:B} {e h:Fin c} {l:Fin r} {i j k:Node q c r}


theorem Game.lift_pair (L:Game (.main e,0,u) (.main e,0,v) k)
    (U:live u) (V:live v):False:=by
  have D:u≠v:=fun h=>L.ne (by rw [h])
  have S:site (.main e,0,u)=Site.inside (q:=q) (r:=r) e 1:=by simp [site,U]
  have T:site (.main e,0,v)=Site.inside (q:=q) (r:=r) e 1:=by simp [site,V]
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
    simp [value,U,V,C] at H
    exact C₀.cap u U v V D w C X Y H
  change t=.bar e at A
  change z=1 at B
  subst t z
  simp [value,U,V] at H
  have K:=L.g₄.align e (mark u) (colour w) (by decide:(0:Loom.B)≠1) rfl
    (by simp [tone,U]) (by simp [tone])
  obtain ⟨z,Z,T⟩:=K
  have E:mark v=z:=by simpa [tone,V] using Z
  subst z
  exact C₀.avoid u U v V D w H T

theorem Game.bar_pair (L:Game (.bar e,1,u) (.bar e,1,v) k):False:=by
  have D:u≠v:=fun h=>L.ne (by rw [h])
  have S:site (.bar e,1,u)=Site.inside (q:=q) (r:=r) e 1:=by simp [site]
  have T:site (.bar e,1,v)=Site.inside (q:=q) (r:=r) e 1:=by simp [site]
  have K:site k=.inside e 1:=(L.slot (S.trans T.symm) D).symm.trans S
  have H:=L.fine (S.trans T.symm) (S.trans K.symm)
  rcases k with ⟨t,z,w⟩
  rcases edge_at K with ⟨A,B,C⟩|⟨A,B⟩
  · change t=.main e at A
    change z=0 at B
    change live w at C
    subst t z
    simp [value,C] at H
    have Q:=L.g₄.align e (colour u) (mark w) (by decide:(1:Loom.B)≠0) rfl
      (by simp [tone]) (by simp [tone,C])
    obtain ⟨z,Z,T⟩:=Q
    have V:colour v=z:=by simpa [tone] using Z
    subst z
    exact C₀.chord w C u v D H T
  change t=.bar e at A
  change z=1 at B
  subst t z
  rcases regular u v w D H with rfl|rfl
  · exact L.g₄.ne rfl
  exact L.g₁.ne rfl

end Torus.Duplex.Fill
