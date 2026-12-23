import TorusFiveArborBranchRayFrostlineSparse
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

def exterior (f:ℕ→F) (i A:F):ℕ:=matrix f 3 (i+1) A+matrix f 3 (i-1) A

theorem limit_row (G:Layer 3 3 6 z f) (X:x<3^3) (C:f (put i x)=A):
    exterior f i A+3*need 3 3 4 (child z i) x≤135:=by
  have K:=Groups.price_step G.good.lip (agree_digit G.tint A) (i:=i) X C 3
  have V:=G.budget.three (put_lt i X)
  rw [row_sum (i:=i) 3 f A zero_ne_one] at K
  norm_num only [Nat.reducePow,Nat.reduceAdd] at K V
  unfold exterior matrix
  omega

theorem fee_three (G:Focus z f i h o A) (K:5≤matrix (f ∘ put i) 2 h A):
    3≤fuel (matrix ((f ∘ put i) ∘ put h) 1) A o:=by
  have X:groupSize 3 2 ((f ∘ put i) ∘ put h) A=matrix (f ∘ put i) 2 h A:=rfl
  rw [row_sum (i:=o) 1 _ _ zero_ne_one,full_size G.solid] at X
  unfold fuel matrix Jetty.tax at *
  norm_num only [Nat.reducePow] at X
  omega

theorem Focus.ceiling (G:Focus z f i h o A) (K:5≤matrix (f ∘ put i) 2 h A)
    (U:11≤matrix f 3 i A) (J:Bridge (matrix (f ∘ put i) 2) h A)
    (V:busy (matrix f 3) i A):
    exterior f i A+3*(matrix f 3 i A)+9*(9+fuel (matrix ((f ∘ put i) ∘ put h) 1) A o)≤
      135+3*matrix (f ∘ put i) 2 h A:=by
  obtain ⟨x,X,C,L⟩:=G.price (G.both V)
  have D:=fee_three G K
  have P:=close G.row G.nine G.agree K U J (seen G.layer G.mixed V) X C (by omega)
  have E:=Groups.price_step G.row.good.lip P (i:=h) X C 3
  have M:=limit_row G.layer (i:=i) (put_lt h X) C
  simp only [Nat.reduceAdd] at E
  unfold matrix at *
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Frostline
