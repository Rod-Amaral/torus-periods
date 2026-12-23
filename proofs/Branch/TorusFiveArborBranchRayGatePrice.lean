import TorusFiveArborBranchRayGateSix
namespace Torus.Pencil.Arbor.Depth.BranchRay.Gate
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
open Torus.Pencil.Arbor.Depth.Quorum
open Torus.Pencil.Arbor.Depth.Chord
variable {l' C U₀ V₀:F} {N J₀ M M₀ b' x' y':ℕ}
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 5000
variable {V:Finset ℕ}
variable {L:F→Quorum.Poll} {D₀:Quorum.Poll}
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
open Torus.Pencil.Arbor.Depth.BranchRay.Zebra
variable {M₁:F→F→ℕ}
open Torus.Chain.Canopy.Last
open Torus.Pencil.Arbor.Depth.BranchRay.Fern
open Torus.Pencil.Arbor.Depth.BranchRay.Thicket
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.Jetty
variable {κ:F→F}
open Torus.Pencil.Arbor.Depth.BranchRay.Frost
open Torus.Pencil.Arbor.Depth.BranchRay.Floe
open Torus.Pencil.Arbor.Depth.BranchRay.Ice
open Torus.Pencil.Arbor.Depth.BranchRay.Rime
variable {u₀ v₀:ℤ} {I J O α β γ:F}
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Porch
variable {h₀ h₁:F}
open Torus.Pencil.Arbor.Depth.BranchRay.Frostline
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {σ:ℕ→ℕ} {Z:ℕ→ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Firth
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ m₁ m₂ m₃:ℕ}
open Torus.Pencil.Arbor.Depth.BranchRay.Fen
open Torus.Pencil.Arbor.Depth.Shoal
open Torus.Pencil.Arbor.Depth.BranchRay.Ferry
open Torus.Pencil.Arbor.Depth.BranchRay.Forest
open Torus.Pencil.Arbor.Depth.BranchRay.Forge
open Torus.Pencil.Arbor.Depth.BranchRay.Foray
open Torus.Pencil.Arbor.Depth.BranchRay.Glen
open Torus.Pencil.Arbor.Depth.BranchRay.Moment
open Torus.Pencil.Arbor.Depth.BranchRay.Glass
open Torus.Pencil.Arbor.Depth.Confluence

theorem Bright.price (G:Bright z f i A B r) (I:i≠l):
    ∃x<3^3,f (put l x)=A ∧ 48≤need 3 3 4 (child z l) x:=by
  obtain ⟨h,K,J⟩:=Torus.Pencil.Trio.other I
  obtain ⟨C,D,P⟩:=G.pair I J.symm K.symm
  have H:=G.grid.good.restrict l
  have T:=G.grid.tint.down G.grid.good.lip l
  have O:OpenLevels 3 3 2 4 z f A:=by
    intro d D W
    rw [show d=3 by omega]
    exact ⟨1,one_ne_zero,fun x X E=>lt_of_le_of_lt (G.loose 1 one_ne_zero x X E) (by decide)⟩
  have L:Beyond 3 3 f l A:=by
    obtain ⟨y,Y,N⟩:=Wave.present_iff.mpr P.right
    exact ⟨h,K,y,Y,N.trans_ne P.ab.symm⟩
  have E:Beyond 3 2 (f ∘ put l) 0 A:=by
    obtain ⟨y,Y,N⟩:=Wave.present_iff.mpr (all_lit P (G.off I) 1)
    exact ⟨1,one_ne_zero,y,Y,N.trans_ne P.ab.symm⟩
  have U:=(O.step G.grid.good G.grid.tint L).step H T E
  have Y:=((Glen.left_count P 0).2 (G.off I)).1
  have V:=(G.loose.down G.grid.good.lip (v:=7) (by decide) l).down H.lip (v:=2) (by decide) 0
  have X:=G.extra I
  obtain ⟨x,Z,C₁,D₁⟩:=six_price (H.restrict 0) (T.down H.lip 0) Y U V (Fern.descend H.lip X 0)
  have A₁:=Groups.price_step H.lip X (i:=0) Z C₁ 3
  have A₂:=G.off I
  unfold matrix at A₂ Y
  rw [A₂,Y] at A₁
  norm_num only [Nat.reduceAdd] at A₁
  exact ⟨put 0 x,put_lt 0 Z,C₁,by omega⟩

end Torus.Pencil.Arbor.Depth.BranchRay.Gate
