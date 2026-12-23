import TorusFiveArborSurveySeats
namespace Torus.Pencil.Arbor.Depth.Survey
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
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Groups
variable {I J L P R₀ S U₀ V W Y:ZMod 3}
open Torus.Chain.Canopy.Last
variable {u₀ v₀ c₀ t₀ b₀ p₀:ℤ}
variable {E₀:F→F}
variable {I₀ J₀ L₀:ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {v₁:ℕ→ℤ}
variable {α β κ ι:F}
open Torus.Pencil.Arbor.Depth.BranchRay.Apex
variable {M:F→F→ℕ} {a₁ a₂ b₁ b₂:F→F}
variable {ρ I₁ L₁ α₁:ZMod p} {φ:ℕ→ZMod p}
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
variable {r' h₀ h₁ h₂ k₀ k₁ k₂ g₀ g₁ g₂ : F}
open Torus.Pencil.Arbor.Depth.BranchRay.Tile
variable {L₁' T₁ T₂ T₃ : F}
open Torus.Pencil.Arbor.Depth.BranchRay.Mesh
open Torus.Pencil.Arbor.Depth.BranchRay.Rim
open Torus.Pencil.Arbor.Depth.BranchRay.Peak
open Torus.Pencil.Arbor.Depth.BranchRay.Summit
open Torus.Pencil.Arbor.Depth.BranchRay
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
open Torus.Pencil.Arbor.Depth.Sheaf
open Torus.Pencil.Arbor.Depth.Reciprocal

theorem Seat.price (G:Seat z g A):∃y<3^3,g y=A ∧ 23≤need 3 2 5 z y:=by
  obtain ⟨i,D,_,T⟩:=G.pick
  obtain ⟨j,J,_⟩:=(G.basin.table (Summit.mixed G.basin) i).2.2 _ D
  have H:=G.basin.good.restrict i
  have U₃:PartialPrefix 3 1 5 (child (child z i) j) ((g ∘ put i) ∘ put j) A:=
    trio_push H.lip T (fun _ R _ X C=>(G.bound R X C).trans (by decide)) _
  obtain ⟨y,Y,C,A₁⟩:=first_bill (H.restrict j).lip U₃ J
  have D₁:=price_step H.lip T (i:=j) Y C 2
  have D₂:=price_step G.basin.good.lip G.aligned (i:=i) (put_lt j Y) C 2
  refine ⟨_,put_lt i (put_lt j Y),C,?_⟩
  have V:=G.large
  unfold matrix at J D
  norm_num only [Nat.reduceAdd] at D₁ D₂
  omega

theorem Firm.toll (G:Firm z g) (X:x<3^4) (i r:F):
    Zebra.peak (matrix g 3) i r≤Flow.toll 3 4 z x 4 r:=by
  have K (u:F):Zebra.hit (matrix g 3) i u r≤Flow.toll 3 4 z x 4 r:=by
    unfold Zebra.hit;split
    · omega
    obtain ⟨y,Y,U⟩:=Peak.hit G.good.lip G.color (i:=i) (A:=u) (by omega) r
    exact U.trans (toll_ge Y (prefix_tint G.color x X y Y) r)
  exact max_le (K 0) (max_le (K 1) (K 2))

theorem Firm.spent (G:Firm z g) (X:x<3^3) (C:g (put i x)=A):
    let M:=matrix g 3
    Zebra.peak M i 1+Zebra.peak M i 2+sumcol M A+3*need 3 2 5 (child z i) x≤135+M i A:=by
  intro M
  have K₁:=G.toll (put_lt i X) i 1
  have K₂:=G.toll (put_lt i X) i 2
  have J:=G.budget.three (put_lt i X)
  rw [flow_parts] at J
  have D:=price_step G.good.lip (agree_digit G.color A) (i:=i) X C 2
  rw [matrix_sum g 3] at D
  change _ ≤135+groupSize 3 3 (g ∘ put i) A
  norm_num only [Nat.reducePow,Nat.reduceAdd,Nat.reduceMul] at J D
  unfold M
  omega

theorem Firm.paid (G:Firm z g) (D:matrix g 3 i A=12)
    (Q:15≤Matrix.rays (matrix g 3) i A 1) (L:15≤Matrix.rays (matrix g 3) i A 2):
    let M:=matrix g 3
    36≤sumcol M A ∧ Zebra.peak M i 1+Zebra.peak M i 2≤42:=by
  have K:=G.seat D Q L
  have Z:= (G.row i A K.aligned (by rw [K.large];decide)).1
  rw [K.large,matrix_sum g 3] at Z
  obtain ⟨x,X,C,V⟩:=K.price
  have U:=G.spent X (i:=i) (A:=A) C
  intro M
  unfold M
  omega

end Torus.Pencil.Arbor.Depth.Survey
