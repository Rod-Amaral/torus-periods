import TorusFiveArborBranchRayFenAtlas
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


theorem Atlas.thirty (G:Atlas z f A B C) (i l:F):
    30≤matrix (f ∘ put i) 4 l A:=by
  unfold matrix
  rw [((G.grid.down i).down l).full]
  have :=G.ten i l
  unfold localf at *
  norm_num;omega

theorem Atlas.ninety (G:Atlas z f A B C) (i:F):90≤matrix f 5 i A:=by
  unfold matrix
  rw [(G.grid.down i).full]
  have :=G.outer i
  unfold matrix at *
  norm_num;omega

theorem Atlas.slim (G:Atlas z f A B C) (i l:F) (J:d=3 ∨ d=4)
    (R:r≠0) (X:x<3^4) (E:localf f i l x=A):
    load 4 d r (localz z i l) x<18:=by
  have H:=G.grid.good
  have T:=G.grid.tint
  unfold localz
  rcases J with rfl|rfl
  · have L:=Peak.limit (H.restrict i) (T.down H.lip i) R (i:=l) X E
    have K:=pair_rays G.ne G.left G.right R (G.swap.thirty i)
      (fun o:F=>show 0≤matrix (f ∘ put i) 4 o C from Nat.zero_le _) l
    norm_num only [Nat.reducePow,Nat.reduceAdd] at L K ⊢
    omega
  have L:=Peak.limit H T R (i:=i) (put_lt l X) E
  rw [load_step (Lip.sub H.lip i)] at L
  have K:=pair_rays G.ne G.left G.right R G.swap.ninety
    (fun o:F=>show 0≤matrix f 5 o C from Nat.zero_le _) i
  norm_num only [Nat.reducePow,Nat.reduceAdd] at L K ⊢
  omega

theorem Atlas.fit81 (G:Atlas z f A B C) (i l:F):
    Fit 2 5 (localz z i l) (localf f i l) A:=
  subfit (G.grid.down i).good.lip (subfit G.grid.good.lip G.fit i) l

theorem Atlas.high (G:Atlas z f A B C) (i l:F) (K:matrix (localf f i l) 2 h A=6):
    PartialPrefix 3 3 5 (child (localz z i l) h) (localf f i l ∘ put h) A ∧
    ∃x<3^3,localf f i l (put h x)=A ∧ 48≤need 3 2 5 (child (localz z i l) h) x:=by
  have P:=(((start G.grid).down i).down l).down h
  have V:=P.gain (A:=A) (by decide) K (subfit ((G.grid.down i).down l).good.lip (G.fit81 i l) h)
  have Y:groupSize 3 3 (localf f i l ∘ put h) A=3^1*6:=(P.grid.full A).trans (congrArg _ K)
  obtain ⟨x,X,D,U⟩:=Reserve.bill (k:=0) (t:=2) (D:=5) (b:=2) P.grid.good V
    (Canopy.blocks P.grid.good.lip P.grid.tint A) Y (by decide)
  rw [show PrimeBudget.cost 3 2 (6-1)=7 by decide] at U
  exact ⟨V.share,x,X,D,by unfold localz;norm_num [Reserve.penalty] at U;omega⟩

theorem Atlas.cluster (G:Atlas z f A B C) (i l:F) (K:matrix (localf f i l) 2 h A=6):
    PartialPrefix 3 4 5 (localz z i l) (localf f i l) A ∧
    ∃x<3^4,localf f i l x=A ∧
      126+groupSize 3 4 (localf f i l) A≤need 4 2 5 (localz z i l) x:=by
  obtain ⟨P,x,X,D,U⟩:=G.high i l K
  have E:=((G.grid.down i).down l)
  have W:groupSize 3 3 (localf f i l ∘ put h) A=18:=
    ((E.down h).full A).trans (congrArg (fun x=>3*x) K)
  have Q (d:ℕ) (J:d=3 ∨ d=4)
      (V:PartialPrefix 3 4 d (localz z i l) (localf f i l) A):
      PartialPrefix 3 4 (d+1) (localz z i l) (localf f i l) A:=by
    have M:PartialPrefix 3 3 d (child (localz z i l) h) (localf f i l ∘ put h) A:=
      fun _ X C _ Y D=>(pow_dvd_pow _ (show d≤5 by omega)).trans (P _ X C _ Y D)
    apply Peak.gather E.good.lip V M (by omega)
    rw [W]
    exact fun _ R _ X C=>G.slim i l J R X C
  have R:=Q 4 (.inr rfl) (Q 3 (.inl rfl) (agree_digit E.tint A))
  have L:=Groups.price_step E.good.lip R (i:=h) X D 2
  rw [W] at L
  exact ⟨R,_,put_lt h X,D,by unfold localz at U ⊢;norm_num only [Nat.reduceAdd] at L;omega⟩

end Torus.Pencil.Arbor.Depth.BranchRay.Fen
