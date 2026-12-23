import TorusFiveArborBranchRayScaledFourth
namespace Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
open Torus.Pencil.Arbor.Depth.Trine
open Torus.Pencil.Arbor.Depth.Halves
variable {p s : ℕ} [Fact p.Prime] {U : Finset ℕ}
open Torus.Pencil.Arbor.Depth.Sector
variable {w w' q' : ℕ}
variable {e h h' o:ZMod 3}
open Torus.Pencil.Arbor.Depth.Canopy
open Torus.PrimeBudget
variable {R : ℕ}
variable {u₁ u₂ : ℕ}
open Torus.Pencil.Arbor.Depth.Reserve

theorem World.spread4 (G:World 1 4 14 5 z f A B):Spread f A:=
  fun i l=>((G.split.down i).down l).count

theorem World.envelope4 (G:World 1 4 14 5 z f A B)
    (K:PartialPrefix 3 4 5 (localz z i l) (localf f i l) A)
    (X:x<3^4) (C:localf f i l x=A):
    row 4 f A (i+(B-A))+row 4 f A (i-(B-A))+
      9*need 4 2 5 (localz z i l) x≤1701 ∧
    row 4 f A (i+(B-A))+row 4 f A (i-(B-A)) + 3*other 4 f A i l+
      9*need 4 2 5 (localz z i l) x≤1701+
      3*residual 4 (weight 4 f A i l) (row 4 f A (i+(B-A)))+
      3*residual 4 (weight 4 f A i l) (row 4 f A (i-(B-A))):=by
  have E:f (put i (put l x))=A:=C
  have W:=Reserve.upper (b:=2) (D:=5) G.good rfl (put_lt i (put_lt l X))
  have D₁:=late_charge G.good.lip (agree_digit G.tint A) (i:=i) (put_lt l X) E 2
  rw [row_sum (i:=i) 5 f A (Ne.symm (sub_ne_zero.mpr G.ne.symm))] at D₁
  have F₁:=late_ge (Lip.sub G.good.lip i) l 4 x 2 5
  have Q:=total_charge (i:=i) (l:=l) (m:=4) (t:=3) (g:=f ∘ put i) G.good G.tint
    G.binary G.ne K X E C (fun j _=>G.spread4.locate G.binary G.ne j) 2
  have U:=spare_step G.good.lip i 5 2 5 (put l x)
  have V:=spare_step (Lip.sub G.good.lip i) l 4 2 5 x
  unfold row weight localz need at *
  norm_num at W D₁ F₁ Q U V ⊢
  omega

theorem World.no4 (G:World 1 4 14 5 z f A B)
    (Q:42≤weight 4 f A i l)
    (K:weight 4 f A i l<54→Tight 1 2 5 18 (localz z i l) (localf f i l) A):
    False:=by
  have H:=(G.down i).down l
  have P:=H.share (by decide) Q K
  obtain ⟨x,X,C,Y⟩:=price (k:=0) (b:=2) H Q P (by decide)
  obtain ⟨U,V⟩:=G.envelope4 (i:=i) (l:=l) P X C
  have :=(G.spread4.row_bounds (i+(B-A))).1
  have :=(G.spread4.row_bounds (i-(B-A))).1
  have :=G.spread4.other_bound i l
  change 162≤need 4 2 5 (localz z i l) x at Y
  unfold residual at V
  split_ifs at V <;> omega
end Torus.Pencil.Arbor.Depth.BranchRay.Scaled
