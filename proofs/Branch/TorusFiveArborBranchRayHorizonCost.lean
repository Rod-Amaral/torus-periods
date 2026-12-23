import TorusFiveArborBranchRayHorizonResidue
namespace Torus.Pencil.Arbor.Depth.BranchRay.Horizon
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
open Torus.Pencil.Arbor.Depth.BranchRay.Harbor
open Torus.Pencil.Arbor.Depth.BranchRay.Haven
open Torus.Pencil.Arbor.Depth.BranchRay.Peak

theorem toll_max {r:ZMod p} (W:∀y<p^m,load m d r z y≤c) (X:x<p^m):
    Flow.toll p m z x d r≤c:=by
  have K:=W _ X
  unfold Flow.toll gap
  obtain ⟨y,Y,V⟩:=exists_mem_eq_sup _ (nonempty_range_iff.mpr (pow_ne_zero m (prime p).ne_zero))
    (fun u=>if (p:ℤ)^d∣z u-z x then load m d r z u-load m d r z x else 0)
  rw [V]
  have :=W y (mem_range.mp Y)
  split <;> omega

theorem side (H:Feasible 3 (m+1) n z) (R:r≠0)
    (J:∀x<3^(m+1),load (m+1) d r z x≤c)
    (L:∀x<3^(m+1),need (m+1) b (d+1) z x≤k) (X:x<3^(m+1)):
    need (m+1) (b+1) d z x≤c+3^m+k:=by
  have V:=toll_max J X
  have Y:=L _ X
  rw [flow_parts]
  rcases (show ∀r:F,r≠0 → r=1 ∨ r=2 by decide) r R with E|E
  · have K:=toll_max (fun y Y=>load_any (d:=d) H.free Y (by decide:(2:F)≠0)) X
    rw [E] at V
    omega
  have K:=toll_max (fun y Y=>load_any (d:=d) H.free Y one_ne_zero) X
  rw [E] at V
  omega

theorem clash (H:Feasible 3 4 12 z) (P:Prefix 3 4 4 z)
    (Q:FlatView 3 4 4 q 2 z) (R:(q:F)≠0) (W:∀x<3^4,load 4 4 (q:F) z x<27)
    (S:∀i:F,∃v:ℕ,(v:F)≠0 ∧ FlatView 3 3 3 v 2 (child z i) ∧
      ∀x<3^3,load 3 3 (v:F) (child z i) x<9)
    (L:∀x<3^4,need 4 2 5 z x≤85):False:=by
  obtain ⟨g,T⟩:=P.tint
  have D (i:F):Flex (child z i) (g ∘ put i):=by
    obtain ⟨v,N,U,J⟩:=S i
    refine ⟨H.restrict i,T.down H.lip i,fun x X=>?_,⟨v,N,U⟩,⟨(v:F),N,J⟩⟩
    have :=Summit.price_full H.lip P X i 3
    have :=side (d:=4) H R (fun y Y=>Nat.le_of_lt_succ (W _ Y)) L (put_lt i X)
    norm_num only [Nat.reducePow,Nat.reduceAdd] at *
    omega
  have M (x:ℕ) (X:x<3^4):load 4 4 (q:F) z x≤25:=by
    have U:=W _ X
    obtain ⟨i,y,Y,rfl⟩:=breakdown X
    have E:=Harbor.row Q T rfl i (g (put i y))
    have F₁:matrix g 3 i (g (put i y))%3≠1:=(D i).residue _
    have G:=Wave.crossing_at T (i:=i) Y rfl (q:F)
    change cross 3 4 (q:F) z i y=Matrix.rays (matrix g 3) i (g (put i y)) (q:F) at G
    change matrix g 3 i (g (put i y))+Matrix.rays (matrix g 3) i (g (put i y)) (q:F)=27 at E
    rw [load_step H.lip,G] at U ⊢
    omega
  apply Horizon.ridge H P Q R W
  · intro i
    obtain ⟨v,N,U,_⟩:=S i
    exact ⟨v,N,U⟩
  exact fun _ X=>side (d:=4) H R M L X
end Torus.Pencil.Arbor.Depth.BranchRay.Horizon
