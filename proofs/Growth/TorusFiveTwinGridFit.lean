import TorusFiveTwinGridScan
import TorusFiveTwinGridTests
namespace Torus.Weave
open Torus.Sixteen Finset

open scoped Classical
variable {m:ℕ} {a b:H} {x y z:V} {d e f g u v w:U} {i j k l:Fin m}

variable {B:Plate m} {P Q R S:Face} {p q r s:U}

theorem fit (L:Long B) (h:Ax d Y e) (hd:d.2=1) (he:e.2=1)
    (a:Seen B u p d e P) (b:Seen B (u+Y) q d e Q)
    (c:Seen B (u+d) r d e R) (k:Seen B (u+e) s d e S) : fits P Q R S=true:=by
  have x:Facing B u d e (side1 R) (side2 S):=⟨L,h,hd,he,c.one h,k.two h⟩
  have y:Facing B (u+Y) d e (side1 S) (side2 R):=
    ⟨L,h,hd,he,by rw [h.alt.de];exact k.one h,by rw [h.ef];exact c.two h⟩
  have z:Facing B (u+d) d e (side1 P) (side2 Q):=
    ⟨L,h,hd,he,by rw [back];exact a.one h,by rw [h.df];exact b.two h⟩
  have w:Facing B (u+e) d e (side1 Q) (side2 P):=
    ⟨L,h,hd,he,by rw [h.last.de];exact b.one h,by rw [back];exact a.two h⟩
  have A:=x.scan a
  have C:=y.scan b
  have D:=z.scan c
  have E:=w.scan k
  simp only [fits,Bool.and_eq_true]
  exact ⟨⟨⟨A.permit L hd he D E,C.permit L hd he (by rw [h.alt.de];exact E)
    (by rw [h.ef];exact D)⟩,D.permit L hd he (by rw [back];exact A)
      (by rw [h.df];exact C)⟩,E.permit L hd he (by rw [h.last.de];exact C)
      (by rw [back];exact A)⟩

theorem no_fit {l:ℕ} (a:10≤l) (b:l≤14)
    (k:(P,Q)∈sheets l) (t:(R,S)∈sheets (19-l)) (g:fits P Q R S=true) : False:=by
  have h:exclude l=true:=by
    interval_cases l
    · exact test10
    · exact test11
    · exact test12
    · exact test13
    exact test14
  have z:=List.all_eq_true.mp (List.all_eq_true.mp h _ k) _ t
  change (!fits P Q R S)=true at z
  rw [g] at z
  contradiction

#print axioms fit
#print axioms no_fit

end Torus.Weave
