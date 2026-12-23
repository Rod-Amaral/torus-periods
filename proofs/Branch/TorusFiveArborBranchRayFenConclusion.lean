import TorusFiveArborBranchRayFenSibling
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


theorem Atlas.packet (G:Atlas z f A B C) (i l:F):
    ∃h:F,12≤groupSize 3 3 (localf (f ∘ put i) l h) A ∧
      PartialPrefix 3 3 4 (localz (child z i) l h) (localf (f ∘ put i) l h) A:=by
  by_cases K:PeakAt (localf f i l) A
  · obtain ⟨h,X⟩:=K
    have H:=G.high i l X
    have V:groupSize 3 3 (localf (f ∘ put i) l h) A=18:=
      ((((G.grid.down i).down l).down h).full A).trans (congrArg (fun x=>3*x) X)
    exact ⟨h,by omega,fun _ X C _ Y D=>
      (pow_dvd_pow _ (show 4≤5 by decide)).trans (H.1 _ X C _ Y D)⟩
  exact ⟨0,G.plain_peer i l K 0,fun _ X C _ Y D=>
    (pow_dvd_pow _ (show 4≤5 by decide)).trans (G.plain_agree i l K 0 _ X C _ Y D)⟩

theorem Atlas.rich (G:Atlas z f A B C) (i:F):
    Rich 5 3 5 (child z i) (f ∘ put i) A:=by
  have K:Rich 6 4 5 z f A:=fun _ U V=>by omega
  apply Floe.split_down K G.grid.good G.grid.tint G.ne
  intro o _
  have :=G.swap.hundred o
  norm_num;omega

theorem Atlas.other (G:Atlas z f A B C) (i l:F) (D:DoubleAt (localf f i l) A)
    (I:l≠o) (X:x<3^4) (K:localf f i l x=A):
    12≤Orchard.bins 4 (f ∘ put i) (tint 3 4 (child z i)) A o
      (tint 3 4 (child z i) (put l x)):=by
  obtain ⟨h,h',N,U,V⟩:=D
  have T:=(G.grid.down i).tint
  have H:=(G.grid.down i).good
  have P:=(G.cluster i l U).1
  have L (v:F) (E:matrix (localf f i l) 2 v A=6):
      18≤matrix ((f ∘ put i) ∘ put l) 3 v A:=by
    unfold matrix
    rw [(((G.grid.down i).down l).down v).full]
    exact le_of_eq (congrArg (fun x=>3*x) E.symm)
  obtain ⟨w,W,Q⟩:=G.packet i o
  apply W.trans
  unfold Orchard.bins groupSize
  rw [←card_image_of_injective _ (put_injective w)]
  apply card_le_card
  intro y Y
  obtain ⟨u,F₀,rfl⟩:=mem_image.mp Y
  obtain ⟨F₁,C₁⟩:=mem_filter.mp F₀
  have F₂:=mem_range.mp F₁
  refine mem_filter.mpr ⟨mem_range.mpr (put_lt w F₂),C₁,?_⟩
  have E:=gather_mass H.lip Q W F₂ C₁
  have Z:=concord H.lip T (G.rich i) P (L _ U) (L _ V) N I (put_lt w F₂) C₁ E X K
  exact (Pure.z_tint ((pow_dvd_pow _ (show 4≤5 by decide)).trans Z) Z).symm

theorem Atlas.noDouble (G:Atlas z f A B C) (i l:F) (D:DoubleAt (localf f i l) A):False:=by
  have X₀:=D
  obtain ⟨_,_,_,K,_⟩:=D
  obtain ⟨_,x,X,E,U⟩:=G.cluster i l K
  have R:=Rime.ray_tail (G.grid.down i).good.lip (agree_digit (G.grid.down i).tint A)
    (i:=l) X E rfl 2
  have V:=G.ceiling i G.hundred (put_lt l X) E
  have T:=G.many i l
  have W:=G.other i l X₀ (o:=l+1) (by simp) X E
  simp only [Matrix.rays,add_zero,sub_zero] at R
  unfold matrix at T
  norm_num only [Nat.reduceAdd,Nat.reducePow,localz,localf] at U V R W
  omega

theorem Atlas.noPeak (G:Atlas z f A B C) (i l:F):¬PeakAt (localf f i l) A:=by
  intro P
  rcases (G.repeat i l P).2 with W|W
  · exact G.noDouble i l W
  exact G.swap.noDouble i l W

theorem fifteen729 (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (Q:¬ConstantClass 6 4 f) (i l h A:F):
    groupSize 3 3 (localf f i l ∘ put h) A≤15:=by
  have P:Plane 1 4 14 z f:=⟨H,T,Q⟩
  obtain ⟨B,C,D,G⟩:=atlas P
  obtain ⟨_,V⟩:=G.frame i l
  have R:=V.rows h
  have X:matrix (localf f i l) 2 h B≠6:=fun E=>G.noPeak i l ⟨h,E⟩
  have Y:matrix (localf f i l) 2 h C≠6:=fun E=>G.swap.noPeak i l ⟨h,E⟩
  have L:matrix (localf f i l) 2 h A≤5:=by
    unfold Row at R
    rcases (show ∀A B C D:F,B≠C → B≠D → C≠D → A=B ∨ A=C ∨ A=D by decide)
      A B C D G.ne G.left G.right with rfl|rfl|rfl <;>omega
  have M:=(((P.down i).down l).down h).full A
  unfold matrix at L
  unfold localf at *
  rw [M]
  norm_num;omega

end Torus.Pencil.Arbor.Depth.BranchRay.Fen
