import TorusFiveArborFifthBig
namespace Torus.Pencil.Trio.Reach
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

open Torus.Pencil.Trio.Gain
variable {h m:ZMod 3} {p q:ℤ} {W:ℕ→ℤ}

namespace Fifth
open Torus.Pencil.Arbor Torus.Pencil.Fuse.Arbor

theorem Two.impossible (E:Two z i l k u r):False:=by
  obtain ⟨m,t,N,P⟩:=E.D.good.duplicate (by decide)
  have Z:0<3^2:=by decide
  obtain ⟨v,F⟩:∃v:T,¬trim 4 z i (pt3 u v 0)≡trim 4 z i (pt3 k m 0)
      [ZMOD (3:ℤ)^3]:=by
    by_contra! h
    obtain ⟨a,b,B⟩:=E.G.varies
    exact B ((E.G.group a b Z Z).mp ((h a).trans (h b).symm))
  obtain ⟨s,S,M⟩:=nextMatch E.uk.symm (E.align m v Z Z) F
  have B:=E.small S (put_lt v Z)
  have A:2*3^2≤cross 3 2 s (trim 4 z i) u (put v 0):=by
    apply pairCross E.uk.symm N 2 2
    intro w e y hy
    apply M _ _ _ _ (Int.ModEq.refl _)
    apply (E.D.group w m hy Z).mpr
    rcases e with rfl|rfl
    · rfl
    exact P
  norm_num at A
  omega

/-- A competing row agreeing with the exceptional fifth digit imposes the same
    directional bound throughout the other five groups. -/
theorem hold4 (H:Feasible 3 6 14 z) (li:l≠i) (ut:u≠t) (S:s≠0)
    (Q:∀v:T,v=t ∨ v=u → ∀y<3^4,matchAt 3 4 0 s
      ((pt3 l v y:ℤ)-put i x) (z (pt3 l v y)-z (put i x))) (hx:x<3^5):
    load 5 4 s (child z i) x≤27:=by
  have A:=pairCross li ut 4 4 Q
  have B:=load_any (d:=4) H.free (put_lt i hx) S
  rw [load_step H.lip] at B
  norm_num at A B
  omega

#print axioms Two.impossible
#print axioms hold4

end Fifth

end Torus.Pencil.Trio.Reach
