import TorusFiveArborBranchRayZebraCell
namespace Torus.Pencil.Arbor.Depth.BranchRay.Zebra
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
open Torus.Pencil.Arbor.Depth.BranchRay.Route


theorem Cell.rise (G:Cell z g A r) (D:4≤matrix g 2 i A)
    (P:Peak.Both (matrix g 2) i A) (T:PartialPrefix 3 2 4 (child z i) (g ∘ put i) A):
    PartialPrefix 3 2 5 (child z i) (g ∘ put i) A:=by
  obtain ⟨j,J,V⟩:=(G.basin.table (mixed G.basin) i).2.2 _ D
  have H:=G.basin.good.restrict i
  have K:=G.basin.grow P V
  have F₁:groupSize 3 1 ((g ∘ put i) ∘ put j) A=2:=J
  apply Peak.gather H.lip T K (by omega)
  intro r' R x X C
  rw [F₁];exact G.bound R X (i:=i) C

theorem Cell.price (G:Cell z g A r) (D:4≤matrix g 2 i A)
    (P:Peak.Both (matrix g 2) i A) (T:PartialPrefix 3 2 4 (child z i) (g ∘ put i) A):
    ∃y<3^3,g y=A ∧ groupSize 3 3 g A+2*matrix g 2 i A+3≤need 3 2 5 z y:=by
  obtain ⟨j,J,V⟩:=(G.basin.table (mixed G.basin) i).2.2 _ D
  have H:=G.basin.good.restrict i
  have U₃:PartialPrefix 3 1 5 (child (child z i) j) ((g ∘ put i) ∘ put j) A:=
    trio_push H.lip (G.rise D P T) (fun _ R _ X C=>(G.bound R X C).trans (by decide)) _
  obtain ⟨y,Y,C,A₁⟩:=first_bill (H.restrict j).lip U₃ J
  have D₁:=price_step H.lip (G.rise D P T) (i:=j) Y C 2
  have D₂:=price_step G.basin.good.lip G.aligned (i:=i) (put_lt j Y) C 2
  refine ⟨_,put_lt i (put_lt j Y),C,?_⟩
  unfold matrix at J ⊢
  norm_num only [Nat.reduceAdd] at D₁ D₂
  omega

theorem Cell.bill (G:Cell z g A r):
    ∃y<3^3,g y=A ∧
      groupSize 3 3 g A + (if groupSize 3 3 g A=12 then 11 else 13)≤need 3 2 5 z y:=by
  obtain ⟨i,D,K,P,T,_⟩:=G.pick
  obtain ⟨y,Y,C,W⟩:=G.price D P T
  have :=G.large
  exact ⟨y,Y,C,by split <;>omega⟩

theorem Cell.deep (G:Cell z g A r) (Q:groupSize 3 3 g A=12)
    (U:∀x<3^3,g x=A → need 3 2 5 z x≤26):Gain 3 5 z g A:=by
  have K:∀j:F,matrix g 2 j A=4 ∧ 0<Matrix.rays (matrix g 2) j A 1 ∧
      0<Matrix.rays (matrix g 2) j A 2:=by
    rcases rich G.basin A ((matrix_sum _ 2 _).symm.trans Q) with V|⟨j,J,H⟩
    · exact V
    have B₁:Peak.Both (matrix g 2) j A:=by
      obtain ⟨v,V,B|B⟩:=H
      · exact Peak.power B V
      unfold Gate at B;omega
    obtain ⟨y,Y,C,W⟩:=G.price (by rw [J];decide) B₁ (warm G.basin (by omega) H)
    have :=U _ Y C;omega
  refine ⟨G.aligned,fun j=>?_⟩
  have V:PartialPrefix 3 2 4 (child z j) (g ∘ put j) A:=by
    intro x X C y Y E
    have W:=G.aligned _ (put_lt j X) C _ (put_lt j Y) E
    rw [dy G.basin.good.lip,pow_succ'] at W
    exact (mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)≠0)).mp W
  have W:=G.rise (by rw [(K j).1]) (K j).2 V
  exact ⟨W,fun h=>⟨trio_push (G.basin.good.restrict j).lip W
    (fun _ R _ X C=>(G.bound R X C).trans (by decide)) h,fun _=>trivial⟩⟩

end Torus.Pencil.Arbor.Depth.BranchRay.Zebra
