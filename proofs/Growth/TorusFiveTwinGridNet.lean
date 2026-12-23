import TorusFiveTwinGridSound
namespace Torus.Weave
open Torus.Sixteen Finset

open scoped Classical
variable {m:ℕ} {a b:H} {x y z:V} {d e f g u v w:U} {i j k l:Fin m}

variable {B:Plate m} {S T R:Side}

theorem Link.weave (L:Short B) (h:Link B (u+d) d S) (ax:Ax d e f) {i j k l m n p q:Bool}
    (eq:w+d=g)
    (a:i=true → B.dbl u v e) (b:j=true → B.dbl u (v+d) e)
    (c:k=true → B.dbl u v f) (r:l=true → B.dbl u (v+d) f)
    (x:m=true → B.dbl u w e) (y:n=true → B.dbl u g e)
    (z:p=true → B.dbl u w f) (t:q=true → B.dbl u g f) :
    (S.thin || !((i && j) || (k && l) || (m && n) || (p && q)))=true:=by
  subst g
  rw [Bool.or_eq_true]
  by_cases E:S.thin=true
  · exact .inl E
  right
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  intro P
  simp only [Bool.and_eq_true,Bool.or_eq_true] at P
  apply E;apply h.thin
  obtain ⟨hd,he,hf,de,df,_⟩:=ax
  rcases P with ((⟨i,j⟩|⟨k,l⟩)|⟨m,n⟩)|⟨p,q⟩
  · exact B.stitch (L.all _) hd he de.symm (a i) (b j)
  · exact B.stitch (L.all _) hd hf df.symm (c k) (r l)
  · exact B.stitch (L.all _) hd he de.symm (x m) (y n)
  exact B.stitch (L.all _) hd hf df.symm (z p) (t q)

theorem Links.net (sh:Short B) (h:Links B u d e f S T R) {L M N O:Demand}
    (a:Sound B u v d e f L) (b:Sound B u (v+d) d e f M)
    (c:Sound B u (v+e) d e f N) (r:Sound B u (v+f) d e f O) :
    Torus.Sixteen.net S T R L M N O=true:=by
  have P:=h.x.weave sh h.ax (h.ax.alt.de v) a.y b.y a.z b.z c.y r.y c.z r.z
  have Q:=h.y.weave sh h.ax.alt (h.ax.de v) a.x c.x a.z c.z b.x r.x b.z r.z
  have W:=h.z.weave sh h.ax.last (h.ax.df v) a.x r.x a.y r.y b.x c.x b.y c.y
  simp only [Torus.Sixteen.net,a.ok,b.ok,c.ok,r.ok,P,Q,W,Bool.and_self]

theorem Links.pass (L:Short B) (h:Links B u X e f S T R) (v:U) :
    good m (B.row u v X e f) S T R=true:=by
  have a:=h.sound L v
  have b:=h.sound L (v+X)
  have c:=h.sound L (v+e)
  have r:=h.sound L (v+f)
  rw [back,h.ax.de,h.ax.df] at b
  rw [h.ax.alt.de,back,h.ax.ef] at c
  rw [h.ax.last.de,h.ax.last.df,back] at r
  rw [good,B.size h.ax]
  exact h.net L a b c r

#print axioms Links.pass

end Torus.Weave
