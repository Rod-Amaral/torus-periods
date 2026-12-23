import TorusFiveArborOrbitRayGoldAction
namespace Torus.Duplex.Gold
open Finset
open scoped Classical
variable {q:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

open Ridge.Rivulet

theorem Mat.eigen {g:Mat q} {x:Pt q} (H:g.det≠0) (E:g.app x=x):
    ∃t:F,t^2+g.det=(g.a+g.d)*t:=by
  rcases x with _|x
  · have C:g.c=0:=by simpa [Mat.app,rep,top,bot] using E
    refine ⟨g.a,?_⟩
    rw [Mat.det,C]
    ring
  refine ⟨g.c*x+g.d,?_⟩
  unfold Mat.det
  linear_combination -g.c*(Mat.eval H E)

variable (f:Frame q)

theorem Frame.free {j:J} (H:j≠0) (x:Pt q):f.apply j x≠x:=by
  intro E
  obtain ⟨t,T⟩:=Mat.eigen (f.determ j) E
  rw [f.det_pose,f.sum] at T
  apply f.no_eigen H (t/2)
  have :=f.two
  field_simp
  linear_combination T

theorem Frame.distinct (x:Pt q):Function.Injective (fun j=>f.apply j x):=by
  intro j k
  revert k
  induction j using WellFounded.induction (measure depth).wf with
  | h j ih=>
    intro k E
    change f.apply j x=f.apply k x at E
    by_cases H:j=0
    · subst j
      rw [f.unit] at E
      by_contra N
      exact f.free (Ne.symm N) x E.symm
    have L:=congrArg (f.apply (generator (back j))) E
    rw [f.generate,f.generate] at L
    have U:=ih (step (back j) j) (closer j H) L
    simpa only [round_trip] using congrArg (step (back j)) U

theorem Frame.two_images {i j:I} (D:i≠j) (x:Pt q):
    f.apply (generator i) x≠f.apply (generator j) x:=
  fun H=>independent i j D (f.distinct x H)

end Torus.Duplex.Gold
