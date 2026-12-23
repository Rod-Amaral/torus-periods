import TorusFiveArborBranchRayMeshUniform
namespace Torus.Pencil.Arbor.Depth.BranchRay.Rim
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
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Groups
variable {I J L P R₀ S U₀ V W Y:ZMod 3}
open Torus.Chain.Canopy.Last
variable {u₀ v₀ c₀ t₀ b₀ p₀:ℤ}
variable {E₀:F→F}
variable {I₀ J₀ L₀:ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {v₁:ℕ→ℤ}
variable {α β κ ι:F}
open Torus.Pencil.Arbor.Depth.BranchRay.Apex
variable {M:F→F→ℕ} {a₁ a₂ b₁ b₂:F→F}
variable {ρ I₁ L₁ α₁:ZMod p} {φ:ℕ→ZMod p}
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
variable {r' h₀ h₁ h₂ k₀ k₁ k₂ g₀ g₁ g₂ : F}
open Torus.Pencil.Arbor.Depth.BranchRay.Tile
variable {L₁' T₁ T₂ T₃ : F}
open Torus.Pencil.Arbor.Depth.BranchRay.Mesh

def Facing (z:ℕ→ℤ) (f:ℕ→F) (A r:F):Prop:=
  ∀x<3^3,f x=A → ∀U⊆range (3^3),
    (∀w∈U,(3:ℤ)^1∣(w:ℤ)-x ∧ matchAt 3 3 1 r ((w:ℤ)-x) (z w-z x)) → U.card≤3

theorem facing (G:Clan z f A B i l x) (_N:h≠i):
    ∃r:F,r≠0 ∧ Facing (child z h) (f ∘ put h) A r ∧
      OpenLevels 3 2 2 6 (child z h) (f ∘ put h) A:=by
  obtain ⟨o,M,L⟩:=(show ∀u v:F,∃o:F,o≠u ∧ o≠v by decide) i h
  obtain ⟨y,Y,C⟩:=Mesh.isolated G M
  let r:=(A-B)/(h-o)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr G.node.ne) (sub_ne_zero.mpr L.symm)
  have E:A-B=r*(h-o):=(div_mul_cancel₀ _ (sub_ne_zero.mpr L.symm)).symm
  have B₁:Beyond 3 3 f h A:=⟨o,L,y,Y,fun V=>G.node.ne (V.symm.trans C)⟩
  refine ⟨r,R,?_,G.node.opened.step G.node.good G.node.tint B₁⟩
  intro u U D W S V
  have Z:W.image (put h)⊆range (3^4):=by
    intro w T
    obtain ⟨v,V,rfl⟩:=mem_image.mp T
    exact mem_range.mpr (put_lt h (mem_range.mp (S V)))
  rw [←card_image_of_injective W (put_injective h)]
  obtain ⟨K,P⟩:=aim G.node.tint U Y (I:=h) (L:=o) D C E L
  apply projection G.node.good.free (put_lt o Y) K R P (by decide:2<4) (by decide) Z
  intro w T
  obtain ⟨v,T₁',rfl⟩:=mem_image.mp T
  exact Sector.transfer G.node.good.lip h (V _ T₁')

theorem different (G:Mesh.Local z f A B) (Open:OpenLevels 3 2 2 6 z f A) (S:Solid 3 2 (f ∘ put i) A)
    (N:l≠i) (X:x<9) (C:f (put l x)=B) (D:Shape z i U₀ V E₀):U₀≠V:=by
  intro F₁
  subst V
  have H:=G.good.restrict i
  have T:=Mesh.g_tint G S
  have K:Solid 3 2 (tint 3 3 z ∘ put i) U₀:=by
    intro y Y
    obtain ⟨j,w,W,rfl⟩:=breakdown Y
    have L:=D.value j (w:F)
    simpa [dot,pos,ZMod.val_natCast,Nat.mod_eq_of_lt (by simpa using W:w<3)] using L
  have P:Prefix 3 2 3 (child z i):=
    fun x X y Y=>(T.diff X Y).mp ((K _ X).trans (K _ Y).symm)
  have Z:Quiet 3 2 (child z i):=quiet_prefix H.lip
    (fun x X y Y=>(pow_dvd_pow _ (by decide:2≤3)).trans (P _ X _ Y))
  have O:=Open.step G.good G.tint (i:=i) ⟨l,N,x,X,fun E=>G.ne (E.symm.trans C)⟩
  apply silent_nine H
  apply spareChain H
  intro d U
  rcases (show d=0 ∨ d=1 ∨ 1<d by omega) with rfl|rfl|L
  · refine ⟨1,one_ne_zero,fun x X=>?_⟩
    rw [Z x X _ (mem_units.mpr one_ne_zero)];decide
  · refine ⟨1,one_ne_zero,fun x X=>?_⟩
    rw [quiet_one H P _ X];decide
  exact (O _ L U).fill S
end Torus.Pencil.Arbor.Depth.BranchRay.Rim
