import TorusFiveArborOrbitRayGoldMat
namespace Torus.Duplex.Gold
open Finset
open scoped Classical
variable {q:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

open Ridge.Rivulet

def Frame.mat (f:Frame q) (g:Q):Mat q:=
  ⟨g.a.atRoot f.w+f.c*g.y.atRoot f.w+f.d*g.z.atRoot f.w,
    g.x.atRoot f.w+f.d*g.y.atRoot f.w-f.c*g.z.atRoot f.w,
    -g.x.atRoot f.w+f.d*g.y.atRoot f.w-f.c*g.z.atRoot f.w,
    g.a.atRoot f.w-f.c*g.y.atRoot f.w-f.d*g.z.atRoot f.w⟩

omit [Fact q.Prime] in
theorem Mat.eq {g h:Mat q} (A:g.a=h.a) (B:g.b=h.b) (C:g.c=h.c) (D:g.d=h.d):g=h:=by
  cases g;cases h;simp_all

variable (f:Frame q)

theorem Frame.det (g:Q):(f.mat g).det=g.norm.atRoot f.w:=by
  simp only [Mat.det,Frame.mat,Q.norm,plus,times f.golden]
  linear_combination -(g.y.atRoot f.w ^2 + g.z.atRoot f.w ^2)*f.norm

theorem Frame.det_pose (j:J):(f.mat (pose j)).det=4:=by
  rw [f.det,unit_norm]
  simp [A.atRoot]

theorem Frame.determ (j:J):(f.mat (pose j)).det≠0:=by
  rw [f.det_pose]
  exact f.four

theorem Frame.sum (g:Q):(f.mat g).a+(f.mat g).d=2*g.a.atRoot f.w:=by
  simp only [Frame.mat]
  ring

theorem Frame.scale (u:A) (g:Q):f.mat (g.scale u)=(f.mat g).scale (u.atRoot f.w):=by
  apply Mat.eq <;> simp only [Frame.mat,Q.scale,Mat.scale,times f.golden] <;> ring

set_option maxHeartbeats 600000 in
theorem Frame.product (g h:Q):f.mat (g.times h)=(f.mat g).mul (f.mat h):=by
  apply Mat.eq <;> simp only [Frame.mat,Q.times,Mat.mul,times f.golden,plus,minus]
  · linear_combination -(g.y.atRoot f.w*h.y.atRoot f.w + g.z.atRoot f.w*h.z.atRoot f.w)*f.norm
  · linear_combination (g.y.atRoot f.w*h.z.atRoot f.w - g.z.atRoot f.w*h.y.atRoot f.w)*f.norm
  · linear_combination -(g.y.atRoot f.w*h.z.atRoot f.w - g.z.atRoot f.w*h.y.atRoot f.w)*f.norm
  linear_combination -(g.y.atRoot f.w*h.y.atRoot f.w + g.z.atRoot f.w*h.z.atRoot f.w)*f.norm

def Frame.apply (f:Frame q) (j:J):Pt q→Pt q:=(f.mat (pose j)).app

theorem Frame.unit (x:Pt q):f.apply 0 x=x:=by
  unfold Frame.apply
  rw [identity_pose]
  rcases x with _|x <;> simp [Frame.mat,Mat.app,top,bot,rep,A.atRoot,f.two]

theorem Frame.generate (i:I) (j:J) (x:Pt q):
    f.apply (generator i) (f.apply j x)=f.apply (step i j) x:=by
  change (f.mat (axis i)).app ((f.mat (pose j)).app x)=(f.mat (pose (step i j))).app x
  rw [←Mat.mul_app _ _ (f.determ j),←f.product]
  rcases steps i j with E|E <;> rw [E,f.scale] <;>
    exact Mat.scale_app _ (by simp [A.atRoot,f.two]) _

end Torus.Duplex.Gold
