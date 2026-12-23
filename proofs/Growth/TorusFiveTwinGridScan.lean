import TorusFiveTwinGridSeen
namespace Torus.Weave
open Torus.Sixteen Finset

open scoped Classical
variable {m:ℕ} {a b:H} {x y z:V} {d e f g u v w:U} {i j k l:Fin m}

variable {B:Plate m} {P:Face} {S T:Side}

theorem Facing.scan (h:Facing B u d e S T) (p:Seen B u v d e P) :
    TrueMark B u d e (Torus.Weave.scan P S T):=by
  have a:=p.a
  have b:=p.b
  have c:=p.c
  have r:=p.r
  have ba:Info B u (v+d+d) P.a:=by rw [back];exact a
  have bc:Info B u (v+d+e) P.c:=by rw [h.ax.df];exact c
  have cr:Info B u (v+Y+d) P.d:=by rw [h.ax.alt.de];exact r
  have cb:Info B u (v+Y+e) P.b:=by rw [h.ax.ef];exact b
  have rc:Info B u (v+e+d) P.c:=by rw [h.ax.last.de];exact c
  have ra:Info B u (v+e+e) P.a:=by rw [back];exact a
  have A:=h.force a b r
  have D:=h.force r rc ra
  have C:=h.force c cr cb
  have G:=h.force b ba bc
  constructor
  · have L:=no_double h.long h.hd h.x (h.ax.alt.de v) A G C D
    have R:=no_double h.long h.he h.y (h.ax.df v) A D G C
    simp only [Torus.Weave.scan,h.clear a b r,h.clear b ba bc,h.clear c cr cb,h.clear r rc ra,
      L,R,Bool.and_self]
  · simp only [Torus.Weave.scan,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    rintro (((⟨j,k⟩|⟨j,k⟩)|⟨j,k⟩)|⟨j,k⟩)
    · exact ⟨_,A j,b.count ▸ k⟩
    · exact ⟨_,G j,ba.count ▸ k⟩
    · exact ⟨_,C j,cr.count ▸ k⟩
    exact ⟨_,D j,rc.count ▸ k⟩
  · simp only [Torus.Weave.scan,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    rintro (((⟨j,k⟩|⟨j,k⟩)|⟨j,k⟩)|⟨j,k⟩)
    · exact ⟨_,A j,r.count ▸ k⟩
    · exact ⟨_,D j,ra.count ▸ k⟩
    · exact ⟨_,G j,bc.count ▸ k⟩
    exact ⟨_,C j,cb.count ▸ k⟩
  simp only [Torus.Weave.scan,Bool.or_eq_true]
  rintro (((j|j)|j)|j)
  · exact ⟨_,A j⟩
  · exact ⟨_,G j⟩
  · exact ⟨_,C j⟩
  exact ⟨_,D j⟩

theorem no_link (L:Long B) (hd:d.2=1) (t:transverse B u d) (r:horizontal B (u+d)) : False:=by
  obtain ⟨v,p,q⟩:=t
  obtain ⟨w,r⟩:=r
  exact B.skew (L.all _ hd) (dn hd) (by decide) (by decide) (notY hd) (notY hd) p q r

theorem TrueMark.permit {a b c:Mark} (L:Long B) (hd:d.2=1) (he:e.2=1)
    (x:TrueMark B u d e a) (y:TrueMark B (u+d) d e b) (z:TrueMark B (u+e) d e c) :
    Torus.Weave.permit a b c=true:=by
  simp only [Torus.Weave.permit,x.ok,Bool.true_and,Bool.and_eq_true,Bool.not_eq_true']
  constructor
  · rw [Bool.eq_false_iff]
    intro E
    rw [Bool.and_eq_true] at E
    exact no_link L hd (x.left E.1) (y.any E.2)
  rw [Bool.eq_false_iff]
  intro E
  rw [Bool.and_eq_true] at E
  exact no_link L he (x.right E.1) (z.any E.2)

#print axioms Facing.scan

end Torus.Weave
