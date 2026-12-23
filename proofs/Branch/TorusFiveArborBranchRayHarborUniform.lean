import TorusFiveArborBranchRayHarborLocal
namespace Torus.Pencil.Arbor.Depth.BranchRay.Harbor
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
open Torus.Pencil.Arbor.Depth.BranchRay.Gulf
open Torus.Pencil.Arbor.Depth.BranchRay.Glade
open Torus.Pencil.Arbor.Depth.BranchRay.Grotto
variable {δ:ℕ}
open Torus.Pencil.Arbor.Depth.BranchRay.Gale
open Torus.Pencil.Arbor.Depth.BranchRay.Guyot
open Torus.Pencil.Arbor.Depth.Reciprocal

theorem even {α:Type} [Fintype α] [DecidableEq α] {f:ℕ→α}
    (Z:#V=Fintype.card α*c)
    (E:∀y∈V,(V.filter (fun v=>f v=f y)).card≤c) (u:α):
    (V.filter (fun v=>f v=u)).card=c:=by
  let k (v:α):= (V.filter (fun y=>f y=v)).card
  have B (v:α):k v≤c:=by
    rcases (V.filter (fun y=>f y=v)).eq_empty_or_nonempty with D|⟨y,Y⟩
    · simp [k,D]
    obtain ⟨Q,T⟩:=mem_filter.mp Y
    rw [←T]
    exact E y Q
  apply (B u).eq_of_not_lt
  intro L
  have D:∑v,k v < ∑_:α,c:=sum_lt_sum (fun v _=>B v) ⟨u,mem_univ _,L⟩
  unfold k at D
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem (fun _ _=>mem_univ _),
    sum_const,card_univ,smul_eq_mul,Z] at D
  exact lt_irrefl _ D


theorem fibres (P:FlatView p m d q 2 z) (S:V⊆range (p^m))
    (M:∀y∈V,Meets p d q z x y 1) (y:ℕ) (Y:y∈V):
    #(V.filter fun v=>Tide.trit p d q 0 z x v=Tide.trit p d q 0 z x y)≤p^(m-2):=by
  apply P y (mem_range.mp (S Y)) _ (Subset.trans (filter_subset _ _) S)
  intro v D
  obtain ⟨W,K⟩:=mem_filter.mp D
  exact (Tide.detect (j:=0) (M y Y) (M v W)).mp K

theorem uniform (P:FlatView p m d q 2 z) (S:V⊆range (p^m))
    (M:∀y∈V,Meets p d q z x y 1) (K:V.card=p*p^(m-2)) (u:ZMod p):
    #(V.filter fun y=>Tide.trit p d q 0 z x y=u)=p^(m-2):=by
  apply even (by rw [ZMod.card];exact K)
  exact fibres P S M

theorem affine {X:ℤ} (M:Meets p d q z x y 1)
    (L:(q':ℤ)-q=(p:ℤ)*X):
    Tide.trit p d q' 0 z x y=Tide.trit p d q 0 z x y-(X:ZMod p)*((y:ZMod p)-x):=by
  let D:=(p:ℤ)^(1+d)
  let a:=Moment.error p d q z x y / D
  have A:D*a=Moment.error p d q z x y:=Int.mul_ediv_cancel' (Moment.test.mp M)
  have K:Moment.error p d q' z x y=D*(a-X*((y:ℤ)-x)):=by
    rw [mul_sub,A,show D=(p:ℤ)*(p:ℤ)^d by unfold D;rw [add_comm 1 d];exact pow_succ' _ _]
    unfold Moment.error
    rw [show (q':ℤ)=q+(p:ℤ)*X by omega]
    ring
  unfold Tide.trit
  rw [K,Int.mul_ediv_cancel_left _ (pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p).ne_zero)),
    Int.cast_sub,Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]

end Torus.Pencil.Arbor.Depth.BranchRay.Harbor
