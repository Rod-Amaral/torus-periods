import TorusFiveArborFringeJoined
import TorusFiveArborBarrierCount
namespace Torus.Pencil.Arbor.Depth.Fringe
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a d b x y k n t u m j q r e v w D K c : ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l h A B C : F} {f:ℕ → F}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Torus.Chain.Canopy.Last
open Torus.Chain.Divide Torus.Chain.Canopy.Jump Torus.Chain.Canopy.Energy
variable {U:Finset ℕ}

theorem Stage.fixed (G:Stage a D c 0 z f) (i:F) (X:x<3^(a+1)) (Y:y<3^(a+1)):
    f (put i x)=f (put i y):=by
  apply (G.tint.diff (put_lt i X) (put_lt i Y)).mpr
  apply G.good.lip
  rw [dx,pow_one]
  exact dvd_mul_right _ _

theorem Stage.silent (G:Stage a D c 0 z f)
    (M:Moves 3 (a+2) f) (i:F):Silent 3 a D (child z i):=by
  have P:0<3^(a+1):=by positivity
  let A:=f (put i 0)
  have S:Solid 3 (a+1) (f ∘ put i) A:=fun _ Y=>G.fixed i Y P
  have U:Beyond 3 (a+1) f i A:=by
    by_contra L
    unfold Beyond at L
    push Not at L
    have V:Solid 3 (a+2) f A:=by
      intro x X
      obtain ⟨l,y,Y,rfl⟩:=breakdown X
      by_cases W:l=i
      · subst l;exact S _ Y
      exact L _ W y Y
    obtain ⟨x,X,y,Y,N⟩:=M
    exact N ((V _ X).trans (V _ Y).symm)
  obtain ⟨l,I,y,Y,C⟩:=U
  apply spareChain (G.good.restrict i)
  rintro (_|d) L
  · exact (G.tint.open_at G.good I Y C).fill S
  exact (((G.room A) (d+1) (by omega) L).down G.good.lip i).fill S

theorem Stage.base (G:Stage a D c 0 z f)
    (M:Moves 3 (a+2) f) (i:F) (X:x<3^(a+1)):Witness a D (child z i) x:=by
  have T:=G.bound
  exact ⟨0,(G.silent M i).filled G.start (G.good.restrict i) (by omega) X⟩

theorem Stage.all (G:Stage a D c 0 z f) (M:Moves 3 (a+2) f)
    (X:x<3^(a+2)):Witness (a+1) D z x:=by
  obtain ⟨i,u,U,rfl⟩:=breakdown X
  exact (G.base M i U).up G.good

end Torus.Pencil.Arbor.Depth.Fringe
