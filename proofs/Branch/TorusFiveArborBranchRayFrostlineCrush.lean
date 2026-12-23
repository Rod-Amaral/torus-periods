import TorusFiveArborBranchRayFrostlineAlly
namespace Torus.Pencil.Arbor.Depth.BranchRay.Frostline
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

theorem crush (G:Focus z f i h o B) (V:busy (matrix f 3) i B)
    (Q:19≤exterior f i B)
    (D:matrix (f ∘ put i) 2 h B=4) (E:matrix (f ∘ put i) 2 l B=6) (I:l≠h)
    (P:PartialPrefix 3 2 3 (child (child z i) l) ((f ∘ put i) ∘ put l) B):False:=by
  obtain ⟨x,X,C,L⟩:=G.price (G.both V)
  have F₁:2≤fuel (matrix ((f ∘ put i) ∘ put h) 1) B o:=by
    unfold matrix at D
    rw [row_sum (i:=o) 1 _ _ zero_ne_one,full_size G.solid] at D
    unfold fuel matrix Jetty.tax
    norm_num only [Nat.reducePow] at D
    omega
  have K:=seen G.layer G.mixed V
  have H:Lip 3 (child z i):=G.row.good.lip
  have T:=agree_digit G.row.tint B
  let c:=tint 3 3 (child z i) (put h x)
  have U:Fixed 2 3 (child z i) (f ∘ put i) B l c:=by
    intro y Y J
    exact forced K T H G.agree P I.symm (by omega) X C Y J
  obtain ⟨e,J,N⟩:=Torus.Pencil.Trio.other I
  have O:=ray_tail H T (i:=h) X C (B:=c) rfl 3
  rw [rays_ext _ I.symm J.symm N.symm,zero_mul,zero_mul,add_zero,U.sum,E] at O
  have M:=limit_row G.layer (i:=i) (put_lt h X) C
  simp only [Nat.reduceAdd] at O
  omega

theorem five_false (G:Focus z f i h o A) (K:matrix (f ∘ put i) 2 h A=5)
    (Q:FiveCase (f ∘ put i) h A o) (N:NoSix (f ∘ put i)):False:=by
  have X:11≤matrix f 3 i A:=by unfold matrix;rw [matrix_sum (f ∘ put i) 2];exact Q.low
  have V:=five_busy G K Q
  have L:=G.ceiling K.ge X Q.bridge V
  have M:=(G.lower K.ge X).1
  have D:=fee_three G K.ge
  have E:sumcol (matrix (f ∘ put i) 2) A≤12:=by
    rw [←matrix_sum];norm_num only [Nat.reduceAdd];unfold matrix at *;omega
  obtain ⟨B,v,l,Y,U,S,J,_,I,P,W⟩:=Q.partner E (by omega)
  have R:Focus z f i h v B:=⟨G.layer,G.mixed,S,J⟩
  have T:=ally G.row G.nine N P W I Y K
  obtain ⟨A₁,B₁⟩:=G.companion K.ge X (by omega) Y
  exact crush R B₁ A₁ U P I T

end Torus.Pencil.Arbor.Depth.BranchRay.Frostline
