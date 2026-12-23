import TorusFiveArborBranchRayFenPacket
namespace Torus.Pencil.Arbor.Depth.BranchRay.Fen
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


theorem Atlas.plain (G:Atlas z f A B C) (i l:F) (P:¬PeakAt (localf f i l) A) (h:F):
    4≤matrix (localf f i l) 2 h A:=by
  obtain ⟨_,Y⟩:=G.frame i l
  have K:=Y.rows h
  have X:matrix (localf f i l) 2 h B≠6:=fun E=>P (G.swap.repeat i l ⟨_,E⟩).1
  unfold Row at K
  omega

theorem Atlas.plain_peer (G:Atlas z f A B C) (i l:F) (P:¬PeakAt (localf f i l) A) (h:F):
    12≤matrix (localf f i l) 3 h A:=by
  have D:=G.plain i l P h
  have L:=(((G.grid.down i).down l).down h).full A
  unfold matrix at *
  unfold localf at *
  rw [L]
  norm_num;omega

theorem Atlas.slim27 (G:Atlas z f A B C) (i l h:F) (P:¬PeakAt (localf f i l) A)
    (J:d=2 ∨ d=3 ∨ d=4)
    (R:r≠0) (X:x<3^3) (E:localf f i l (put h x)=A):
    load 3 d r (child (localz z i l) h) x<6:=by
  rcases J with rfl|J
  · have H:=((G.grid.down i).down l)
    have L:=Peak.limit H.good H.tint R (i:=h) X E
    have V:¬PeakAt (localf f i l) B:=fun D=>P (G.swap.repeat i l D).1
    have K:=pair_rays G.ne G.left G.right R (G.swap.plain_peer i l V)
      (fun o:F=>show 0≤matrix (localf f i l) 3 o C from Nat.zero_le _) h
    norm_num only [Nat.reducePow,Nat.reduceAdd,localf,localz] at L K ⊢
    omega
  have L:=G.slim i l J R (put_lt h X) E
  rw [load_step ((G.grid.down i).down l).good.lip] at L
  unfold localz;omega

theorem Atlas.plain_agree (G:Atlas z f A B C) (i l:F) (P:¬PeakAt (localf f i l) A) (h:F):
    PartialPrefix 3 3 5 (child (localz z i l) h) (localf f i l ∘ put h) A:=by
  have V:=(((start G.grid).down i).down l).down h
  obtain ⟨o,O,_⟩:=V.grid.busy (G.plain i l P h)
  have W:=subfit ((G.grid.down i).down l).good.lip (G.fit81 i l) h
  have L:PartialPrefix 3 2 5 (child (child (localz z i l) h) o)
      ((localf f i l ∘ put h) ∘ put o) A:=
    ((V.down o).leaf (subfit V.grid.good.lip W o)).share
  have Y:groupSize 3 2 ((localf f i l ∘ put h) ∘ put o) A=6:=
    ((V.grid.down o).full A).trans (congrArg (fun x=>3*x) O)
  have Q (d:ℕ) (J:d=2 ∨ d=3 ∨ d=4)
      (U:PartialPrefix 3 3 d (child (localz z i l) h) (localf f i l ∘ put h) A):
      PartialPrefix 3 3 (d+1) (child (localz z i l) h) (localf f i l ∘ put h) A:=by
    have M:PartialPrefix 3 2 d (child (child (localz z i l) h) o)
        ((localf f i l ∘ put h) ∘ put o) A:=
      fun _ X C _ Z E=>(pow_dvd_pow _ (show d≤5 by omega)).trans (L _ X C _ Z E)
    apply Peak.gather V.grid.good.lip U M (by omega)
    rw [Y]
    exact fun _ R _ X C=>G.slim27 i l h P J R X C
  exact Q 4 (by decide) (Q 3 (by decide) (Q 2 (by decide) (agree_digit V.grid.tint A)))

end Torus.Pencil.Arbor.Depth.BranchRay.Fen
