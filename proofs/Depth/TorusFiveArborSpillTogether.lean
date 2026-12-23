import TorusFiveArborSpillWithin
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

theorem ExceptionAt.share (T:ExceptionAt z i o u)
    (H:Feasible 3 (a+5) (a+5+(b+1)) z) (P₁:¬Active (root 3 z))
    (Q:¬Quiet 3 (a+5) z) (E:BoundThree (a+4) b z) (N:j₀≠o) (L:l≠i)
    (X:x<3^(a+3)) (Y:y<3^(a+4)):
    z (put i (put j₀ x)) ≡ z (put l y) [ZMOD (↑(3:ℕ):ℤ)^(a+2)]:=by
  have B:=T.in_row H P₁ Q E.cheap L
  have V:=(T.in_cell H E N).lower (Nat.le_succ (a+1))
  have G:=no_second (Lip.sub H.lip i) (H.restrict i).free T.vary j₀
  have W:=one_only H Q P₁ E.cheap (T.clear H.lip P₁ N) G
  have K:=align H P₁ L G W V B
  exact (carry H.lip V X (by positivity)).trans (K.trans (B.mod_put H.lip (by positivity) Y))

theorem ExceptionAt.together (T:ExceptionAt z i o u)
    (H:Feasible 3 (a+5) (a+5+(b+1)) z) (P₁:¬Active (root 3 z))
    (Q:¬Quiet 3 (a+5) z) (E:BoundThree (a+4) b z):
    ∃v:ℤ,∀l j:F,(l,j)≠(i,o)→∀x<3^(a+3),
      z (put l (put j x))≡v [ZMOD (↑(3:ℕ):ℤ)^(a+2)]:=by
  have X:0<3^(a+3):=by positivity
  have Y:0<3^(a+4):=by positivity
  have L:i+1≠i:=by simp
  have N:o+1≠o:=by simp
  refine ⟨z (put (i+1) 0),?_⟩
  intro l j M x Z
  by_cases P:l=i
  · subst l
    exact T.share H P₁ Q E (fun V=>M (by rw [V])) L Z Y
  exact (T.share H P₁ Q E N P X (put_lt j Z)).symm.trans (T.share H P₁ Q E N L X Y)

end Torus.Pencil.Arbor.Depth.Spill
