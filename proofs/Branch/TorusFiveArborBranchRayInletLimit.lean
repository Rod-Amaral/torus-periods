import TorusFiveArborBranchRayInletTone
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

theorem project (G:Cup 2 3 3 5 z f)
    (S:Solid 3 3 (f ∘ put i) A) (R:r≠0) (Y:0<Matrix.rays (matrix f 3) i A r)
    (T:Tint 3 3 3 (child z i) g):Patch (child z i) g r:=by
  refine ⟨G.good.restrict i,T,fun x X=>?_,R,Foray.line_eq G.good G.tint S R Y T,fun x X=>?_⟩
  · have V:=Groups.price_step G.good.lip (agree_digit G.tint A) (i:=i) X (S _ X) 3
    have K:=G.budget.three (put_lt i X)
    have C:=Guyot.mass63 G S
    rw [full_size S] at V
    norm_num only [Nat.reducePow,Nat.reduceAdd] at *
    omega
  have E:=Peak.limit G.good G.tint R (i:=i) (A:=A) X (S _ X)
  norm_num only [Nat.reducePow,Nat.reduceAdd] at E
  omega

theorem six (G:Cup 2 3 3 5 z f)
    (S:Solid 3 3 (f ∘ put i) A) (I:i≠l) (U:A≠B) (J:3<matrix f 3 l B)
    (T:Tint 3 3 3 (child z i) g):
    ∃r A₁ B₁:F,Patch (child z i) g r ∧ A₁≠B₁ ∧ Binary 3 g A₁ B₁ ∧
      ∀h:F,matrix g 2 h A₁=6:=by
  let r:=(B-A)/(l-i)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr U.symm) (sub_ne_zero.mpr I.symm)
  have K:B-A=r*(l-i):=(div_mul_cancel₀ _ (sub_ne_zero.mpr I.symm)).symm
  have L:3<Matrix.rays (matrix f 3) i A r:=by
    obtain ⟨h,J₀,L⟩:=Torus.Pencil.Trio.other I
    rw [rays_ext _ I L.symm J₀.symm,show A+r*(l-i)=B by rw [←K];ring]
    omega
  have D:=project G S R (by omega) T
  have V (x:ℕ) (X:x<3^3):load 3 3 r (child z i) x≤7:=by
    have E:=Peak.limit G.good G.tint R (i:=i) (A:=A) X (S _ X)
    norm_num only [Nat.reducePow,Nat.reduceAdd] at E
    omega
  obtain ⟨A₁,B₁,N,Q,W⟩:=D.binary V
  refine ⟨r,A₁,B₁,D,N,Q,fun h=>?_⟩
  have E:=Gale.mass (a:=1) G.good G.tint S I U J T N Q h A₁
  have :=W h
  norm_num only [Nat.reducePow,Nat.reduceAdd] at *
  omega

theorem limit (G:Cup 2 3 3 5 z f)
    (S:Solid 3 3 (f ∘ put i) A) (I:i≠l) (U:A≠B) (J:3<matrix f 3 l B):
    groupSize 3 4 f A=63:=by
  obtain ⟨r,a,b,P,_,_,V⟩:=six G S I U J (Foray.next_tint G.good.lip G.tint S)
  obtain ⟨x,X,_,W⟩:=P.press V 0
  have E:=Groups.price_step G.good.lip (agree_digit G.tint A) (i:=i) (put_lt 0 X)
    (S _ (put_lt 0 X)) 3
  have K:=G.budget.three (put_lt i (put_lt 0 X))
  have C:=Guyot.mass63 G S
  rw [full_size S] at E
  norm_num only [Nat.reducePow,Nat.reduceAdd] at *
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Inlet
