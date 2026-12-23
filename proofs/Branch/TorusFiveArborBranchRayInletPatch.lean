import TorusFiveArborBranchRayHorizonConclusion
namespace Torus.Pencil.Arbor.Depth.BranchRay.Inlet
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
open Torus.Pencil.Arbor.Depth.BranchRay.Horizon

structure Patch (z:ℕ→ℤ) (g:ℕ→F) (r:F):Prop where
  good:Feasible 3 3 11 z
  color:Tint 3 3 3 z g
  low:∀y<3^3,need 3 3 4 z y≤33
  nz:r≠0
  diag:∀i A:F,matrix g 2 i A+Matrix.rays (matrix g 2) i A r=9
  strict:∀x<3^3,load 3 3 r z x<9

theorem Patch.room (G:Patch z g r):Room 3 2 3 z:=⟨r,G.nz,G.strict⟩

theorem Patch.mixed (G:Patch z g r) (i A:F):¬Solid 3 2 (g ∘ put i) A:=by
  intro S
  have E:=Matrix.one_color G.good G.color G.room S
  have H:=G.good.restrict i
  have P:Prefix 3 2 3 (child z i):=
    fun x X y Y=>((G.color.down G.good.lip i).diff X Y).mp ((S _ X).trans (S _ Y).symm)
  obtain ⟨w,T⟩:=P.tint
  have K (x:ℕ) (X:x<3^2):need 2 3 4 (child z i) x≤5:=by
    have V:=Groups.price_step G.good.lip (agree_digit G.color A) (i:=i) X (S _ X) 3
    have W:=G.low _ (put_lt i X)
    rw [full_size S,full_size E] at V
    norm_num at V
    omega
  obtain ⟨⟨y,Y,U⟩,_⟩:=Peak.full_big H T (Peak.drop_room G.good.lip G.room i)
    (fun _ X=>lt_of_le_of_lt (K _ X) (by decide))
  exact U.not_gt (Nat.lt_succ_of_le (K _ Y))

theorem Patch.twice (G:Patch z g r) (I:0<matrix g 2 i A):
    2*matrix g 2 i A≤groupSize 3 3 g A:=by
  have D:=G.diag i A
  have J:=Matrix.rays_bound G.good G.color I (neg_ne_zero.mpr G.nz)
  have X:=Passage.full_sums g A i 2
  norm_num only [Nat.reducePow,Nat.reduceAdd] at *
  rcases (show ∀r:F,r≠0 → r=1 ∨ r=2 by decide) r G.nz with V₁|V₁
  · rw [V₁] at D J
    rw [show -(1:F)=2 by decide] at J
    omega
  rw [V₁] at D J
  rw [show -(2:F)=1 by decide] at J
  omega

theorem Patch.close (G:Patch z g r) (D:groupSize 3 3 g A≤matrix g 2 i A+6)
    (s:F) (R:s≠0) (X:x<3^2) (C:g (put i x)=A):load 2 3 s (child z i) x<3:=by
  have P:=Peak.limit G.good G.color (i:=i) R X C
  have J:=Peak.limit G.good G.color (i:=i) (neg_ne_zero.mpr R) X C
  have V:=Passage.full_sums g A i 2
  norm_num only [Nat.reducePow,Nat.reduceAdd] at *
  rcases (show ∀r:F,r≠0 → r=1 ∨ r=2 by decide) s R with W|W
  · rw [W] at P J ⊢
    rw [show -(1:F)=2 by decide] at J
    omega
  rw [W] at P J ⊢
  rw [show -(2:F)=1 by decide] at J
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Inlet
