import TorusFiveArborGapSecant
namespace Torus.ArcGap
open Finset TangentProof
variable {p:ℕ} [Fact p.Prime] {S:Finset (XY p)} {O u v w:XY p}
local notation "K" => ZMod p
noncomputable section

variable (Q:Quadratic S O)

def Quadratic.on (z:XY p):Prop:=Surface Q.a Q.b Q.c (Q.W z) (Q.X z)

theorem Quadratic.distinct (L:u≠v):Q.W v≠Q.W u ∨ Q.X v≠Q.X u:=by
  by_contra! R
  apply L
  have E (f:XY p→K) (h:Form f):f u=f v:=by
    obtain ⟨a,b,G⟩:=Q.frame.expand _ h
    rw [G u,G v,R.1,R.2]
  exact Prod.ext (E _ ⟨1,0,0,fun _=>by simp⟩) (E _ ⟨0,1,0,fun _=>by simp⟩)

theorem Quadratic.unit (U:Q.on u) (ne:u≠O):Q.W u≠0:=by
  intro W
  unfold Quadratic.on Surface at U
  rw [W,mul_zero,zero_pow (by decide:2≠0),mul_zero,add_zero,add_zero] at U
  have V:Q.X u=0:=sq_eq_zero_iff.mp ((mul_eq_zero.mp U.symm).resolve_left Q.nonzero)
  exact (Q.distinct ne).elim (fun E=>E (Q.frame.vanish.1.trans W.symm))
    (fun E=>E (Q.frame.vanish.2.trans V.symm))

theorem Quadratic.chord (U:Q.on u) (V:Q.on v) (J:Q.on w)
    (hu:u≠O) (hv:v≠O) (uv:u≠v) (uw:u≠w) (vw:v≠w):
    det u v w≠0:=by
  intro E
  obtain ⟨a,b,c,F⟩:=Q.wform
  obtain ⟨d,e,f,G⟩:=Q.xform
  have D:(Q.W v-Q.W u)*(Q.X w-Q.X u)=(Q.X v-Q.X u)*(Q.W w-Q.W u):=by
    rw [F v,F u,F w,G v,G u,G w]
    unfold det at E
    linear_combination (a*e-b*d)*E
  exact Surface.radial U V Q.nonzero (Q.unit U hu) (Q.unit V hv) (Q.distinct uv)
    (secant_cost U V J D (Q.distinct uv) (Q.distinct uw) (Q.distinct vw))

theorem Quadratic.arc {T:Finset (XY p)} (H:∀u∈T,Q.on u):Arc T:=by
  intro u U v V w W uv uw vw L
  by_cases hu:u=O
  · subst u
    apply Q.chord (H v V) (H w W) (H O U) uv.symm uw.symm vw uv.symm uw.symm
    unfold det at *
    linear_combination L
  by_cases hv:v=O
  · subst v
    apply Q.chord (H u U) (H w W) (H O V) uv vw.symm uw uv vw.symm
    unfold det at *
    linear_combination -L
  exact Q.chord (H u U) (H v V) (H w W) hu hv uv uw vw L

end
end Torus.ArcGap
