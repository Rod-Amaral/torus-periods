import TorusFiveArborSpillTogether
namespace Torus.Pencil.Arbor.Depth.Spill
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Fuse Torus.Pencil.Fuse.Wing Torus.Pencil.Fuse.Arbor
variable {x y d a b t n j k s : ℕ} {z : ℕ→ℤ} {C:Policy 3}
local notation "F" => ZMod 3
variable {i l r h u o : ZMod 3}
open Torus.Pencil.Fuse.Envelope
variable {f:ℕ→ZMod 3} {v w m:ZMod 3}
open Torus.Pencil.Fuse.Arbor.BranchRay
variable {M:Map'} {q e A B p P Q X Y:ℕ}
variable {S:F→Fin 24}
open Torus.Pencil.Arbor.Depth.Globe
open Torus.Pencil.Arbor.Depth.BranchRay.Early
variable {m₀:ℕ}
variable {p₀:ℕ} [Fact p₀.Prime] {ρ σ:ZMod p₀} {I O:ℤ}
variable {g:ℕ→ZMod 3}
open Torus.Pencil.Arbor.Depth.Lens Torus.Pencil.Arbor.Depth.Canopy
open Torus.Pencil.Arbor.Depth.Sector
open Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Arbor.Depth.Wave
variable {c e₀ j₀ t₀ r₀:ZMod 3} {α β:F→F}
open Torus.Pencil.Arbor.Depth.Stream

theorem linked (L:Lip 3 z) (P₁:¬Active (root 3 z)) (U:∀l j:F,Trio.color z l j=u):
    Prefix 3 (a+2) 2 z:=by
  let v:ℤ:=(root 3 z 0).val+3*(u.val:ℤ)
  have Z (x:ℕ) (X:x<3^(a+2)):z x≡v [ZMOD (↑(3:ℕ):ℤ)^2]:=by
    obtain ⟨l,y,Y,rfl⟩:=breakdown X
    obtain ⟨j,t,_,rfl⟩:=breakdown Y
    have B:root 3 z l=root 3 z 0:=Classical.byContradiction (fun g=>P₁ ⟨l,0,g⟩)
    have D:child z l (put j t)≡u.val [ZMOD (3:ℕ)]:=by
      rw [←ZMod.intCast_eq_intCast_iff,residue (Lip.sub L l),Int.cast_natCast,
        ZMod.natCast_zmod_val]
      exact U l j
    rw [digit_div L l,B]
    exact ((Int.ModEq.mul_left' (c:=(3:ℤ)) D).add_left _)
  exact fun x X y Y=>Int.modEq_iff_dvd.mp ((Z x X).trans (Z y Y).symm)

theorem isolated (H:Feasible 3 (a+5) (a+5+(b+1)) z) (P₁:¬Active (root 3 z))
    (Q:¬Quiet 3 (a+5) z) (E:BoundThree (a+4) b z) (U:¬Prefix 3 (a+5) 2 z):
    ∃i o u:F,ExceptionAt z i o u:=by
  obtain ⟨i,o,u,T⟩:=E.cheap.eight H Q P₁
  refine ⟨i,o,u,T,?_⟩
  intro K
  apply U
  apply linked (u:=u) H.lip P₁
  intro l j
  by_cases X:(l,j)=(i,o)
  · obtain ⟨rfl,rfl⟩:=Prod.mk.inj X
    exact K
  exact T l j X

theorem extended (H:Feasible 3 (a+5) (a+5+(b+1)) z) (P₁:¬Active (root 3 z))
    (Q:¬Quiet 3 (a+5) z) (E:BoundThree (a+4) b z) (U:¬Prefix 3 (a+5) 2 z):
    ∃i o:F,∃v:ℤ,∀l j:F,(l,j)≠(i,o)→∀x<3^(a+3),
      z (put l (put j x))≡v [ZMOD (↑(3:ℕ):ℤ)^(a+2)]:=by
  obtain ⟨i,o,u,T⟩:=isolated H P₁ Q E U
  exact ⟨i,o,T.together H P₁ Q E⟩

end Torus.Pencil.Arbor.Depth.Spill
