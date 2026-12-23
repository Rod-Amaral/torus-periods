import TorusFiveArborOrbitRayGoldFixed
namespace Torus.Duplex.Gold
open Finset
open scoped Classical
variable {q:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

open Ridge.Rivulet

structure Mat (q:ℕ) where
  a:ZMod q
  b:ZMod q
  c:ZMod q
  d:ZMod q

def Mat.det (g:Mat q):F:=g.a*g.d-g.b*g.c
def Mat.scale (t:F) (g:Mat q):Mat q:=⟨t*g.a,t*g.b,t*g.c,t*g.d⟩
def Mat.mul (g h:Mat q):Mat q:=
  ⟨g.a*h.a+g.b*h.c,g.a*h.b+g.b*h.d,g.c*h.a+g.d*h.c,g.c*h.b+g.d*h.d⟩

def rep (a b:F):Pt q:=if b=0 then none else some (a/b)

def Mat.app (g:Mat q) (x:Pt q):Pt q:=
  rep (g.a*top x+g.b*bot x) (g.c*top x+g.d*bot x)

theorem rep_scale {t:ZMod q} (H:t≠0) (a b:F):rep (t*a) (t*b)=rep a b:=by
  simp [rep,H,mul_div_mul_left]

theorem Mat.hom (g:Mat q) (H:g.det≠0) (x:Pt q):
    ∃t:F,t≠0 ∧ g.a*top x+g.b*bot x=t*top (g.app x) ∧
      g.c*top x+g.d*bot x=t*bot (g.app x):=by
  let a:=g.a*top x+g.b*bot x
  let b:=g.c*top x+g.d*bot x
  change ∃t:F,t≠0 ∧ a=t*top (rep a b) ∧ b=t*bot (rep a b)
  by_cases B:b=0
  · have A:a≠0:=by
      intro E
      apply H
      unfold a at E
      unfold b at B
      unfold Mat.det
      rcases x with _|x <;> simp only [top,bot] at E B
      · linear_combination g.d*E-g.b*B
      linear_combination g.a*B-g.c*E
    exact ⟨a,A,by simp [rep,B,top],by simp [rep,B,bot]⟩
  exact ⟨b,B,by simp [rep,B,top];field_simp,by simp [rep,B,bot]⟩

theorem Mat.scale_app (g:Mat q) {t:ZMod q} (H:t≠0) (x:Pt q):
    (g.scale t).app x=g.app x:=by
  unfold Mat.app
  simp only [Mat.scale,mul_assoc,←mul_add]
  exact rep_scale H _ _

theorem Mat.mul_app (g h:Mat q) (H:h.det≠0) (x:Pt q):
    (g.mul h).app x=g.app (h.app x):=by
  obtain ⟨t,T,A,B⟩:=h.hom H x
  unfold Mat.app
  change rep _ _=rep (g.a*top (h.app x)+g.b*bot (h.app x)) (g.c*top (h.app x)+g.d*bot (h.app x))
  rw [←rep_scale T (g.a*top (h.app x)+g.b*bot (h.app x)) (g.c*top (h.app x)+g.d*bot (h.app x))]
  simp only [Mat.mul]
  congr 1
  · linear_combination g.a*A+g.b*B
  linear_combination g.c*A+g.d*B

theorem Mat.eval {g:Mat q} {x y:ZMod q} (H:g.det≠0) (E:g.app (some x)=some y):
    g.a*x+g.b=(g.c*x+g.d)*y:=by
  obtain ⟨t,T,A,B⟩:=g.hom H (some x)
  rw [E] at A B
  simp only [top,bot,mul_one] at A B
  rw [A,B]

theorem Mat.pole {g:Mat q} {x:ZMod q} (E:g.app (some x)=none):g.c*x+g.d=0:=by
  simpa [Mat.app,rep,top,bot] using E

end Torus.Duplex.Gold
