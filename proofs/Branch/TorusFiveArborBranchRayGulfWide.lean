import TorusFiveArborBranchRayGulfField
namespace Torus.Pencil.Arbor.Depth.BranchRay.Gulf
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
open Torus.Pencil.Arbor.Depth.BranchRay.Gate

theorem internal10 (G:Cup 2 4 2 7 z f)
    (S:Solid 3 3 (f ∘ put i) A) (R:r≠0)
    (T:PartialPrefix 3 4 4 z f A)
    (Y:69≤groupSize 3 4 f A) (W:∀x<3^4,f x=A → load 4 4 r z x≤10):False:=by
  obtain ⟨l,h,I,J,K⟩:∃l h:F,i≠l ∧ i≠h ∧ l≠h:=
    ⟨i+1,i-1,(show ∀i:F,i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1 by decide) i⟩
  have E:matrix f 3 i A=27:=full_size S
  have :=next15 G S I
  have :=next15 G S J
  have V:=sum_total f 3 A I J K
  norm_num only [Nat.reduceAdd] at V
  have Q:=force G.good.lip T I J K W (by omega) (by omega) (by omega) (by omega)
  have H:=G.good.restrict i
  have P:Prefix 3 3 4 (child z i):=fun _ X _ Y=>Q _ X (S _ X) _ Y (S _ Y)
  have Z:Silent 3 2 5 (child z i):=by
    apply prefixSilent H P R
    apply P.gap H.lip
    intro x X
    have :=less G.good.lip W (v:=3) (by decide) i x X (S x X)
    norm_num only [Nat.reducePow,Nat.reduceAdd] at *
    omega
  apply Forge.over H (G.budget.down G.good (prefix_tint G.tint) i) (by decide)
  exact fun x X d D=>Z _ X _ (by omega)

theorem Basin5.not_full (G:Basin5 z f i o A) (R:r≠0)
    (W:∀x<3^5,f x=A→load 5 4 r z x≤30) (u:F):
    stripe 4 f (tint 3 4 z) A i u<matrix f 4 i A:=by
  by_contra! L
  have E:stripe 4 f (tint 3 4 z) A i u=matrix f 4 i A:=
    le_antisymm ((card_le_card (filter_subset _ _)).trans (pocket_size f A i).le) L
  exact internal10 (G.grid.down i) G.core R
    (aligned G.grid.good.lip (agree_digit G.grid.tint A) E)
    G.card (less G.grid.good.lip W (by decide) i)

theorem rowpart (z:ℕ→ℤ) (f:ℕ→F) (A B:F):
    groupSize 3 4 (mark 3 z f A B) 0=sumcol (array z f A) B:=by
  rw [matrix_sum,sumcol,sumcol,part_count,part_count,part_count]
  rfl

theorem Basin5.wide (G:Basin5 z f i o A)
    (Q:0<stripe 4 f (tint 3 4 z) A i B):
    matrix f 4 i A≤stripe 4 f (tint 3 4 z) A i B+47:=by
  obtain ⟨_,K⟩:=G.board
  obtain ⟨u,D⟩:=rebase_count G.grid.good.lip (agree_digit G.grid.tint A) Q
  rw [rowpart] at D
  rw [D] at Q ⊢
  exact K.wide Q

theorem Basin5.hole (G:Basin5 z f i o A):
    ∃B:F,stripe 4 f (tint 3 4 z) A i B=0:=by
  obtain ⟨_,K⟩:=G.board
  obtain ⟨V,Z⟩:=K.empty
  rw [←rowpart] at Z
  by_contra! L
  have E (u:F):∃x<3^4,f (put i x)=A ∧ tint 3 4 z (put i x)=u:=
    stripe_point (Nat.pos_of_ne_zero (L u))
  choose x X C using E
  let g:F→F:=fun u=>tint 3 3 (child z i) (x u)
  have D:Function.Injective g:=by
    intro u v U
    have :=(rebase G.grid.good.lip (agree_digit G.grid.tint A) (X v)
      (C v).1 (X u) (C u).1).mpr U
    exact (C u).2.symm.trans (this.trans (C v).2)
  obtain ⟨u,U⟩:=Finite.surjective_of_injective D V
  have M:0<groupSize 3 4 (mark 3 (child z i) (f ∘ put i) A V) 0:=
    Wave.present_iff.mp ⟨x u,X u,(Confluence.marked _ _ _ _ _ _).mpr ⟨(C u).1,U⟩⟩
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Gulf
