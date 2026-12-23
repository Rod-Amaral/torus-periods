import TorusFiveArborBranchRayRimPay
namespace Torus.Pencil.Arbor.Depth.BranchRay.Rim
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

theorem heavy_pay (G:Clan z f A B i l x) (D:Rows54 (Matrix.next z i) U₀ V E₀):
    ∃y<3^3,Matrix.next z i y=U₀ ∧ 25≤need 3 2 5 (child z i) y:=by
  obtain ⟨y,Y,C,P⟩:=five_pay G D 0
  have K:=G.whole (U₀:=U₀) (fun u=>(D.five u).ge)
  have L:=price_step G.good.lip K (i:=0) Y C 2
  have J:groupSize 3 2 (Matrix.next z i ∘ put (0:F)) U₀=5:=D.five 0
  have Z:groupSize 3 3 (Matrix.next z i) U₀=3*5:=
    (cells_eq z G.all U₀).symm.trans (count_cell G (fun h=>D.five h))
  refine ⟨_,put_lt 0 Y,C,?_⟩
  unfold base at P
  rw [Z] at L
  norm_num only [Nat.reduceAdd] at L
  omega

theorem reach (G:Clan z f A B i l x) (O:Outside z f A) (D:Rows54 (Matrix.next z i) U₀ V E₀)
    (N:h≠i) (Y:y<3^3) (C:Matrix.next z i y=U₀):
    12≤rate 3 z i h y:=by
  apply (dozen G O D N).trans
  apply card_le_card
  intro v V₁
  obtain ⟨W,P,Q⟩:=mem_filter.mp V₁
  refine mem_filter.mpr ⟨W,?_⟩
  exact equal_tint ((G.node.tint.diff (put_lt i Y) (put_lt (a:=3) h (mem_range.mp W))).mp
    ((G.all _ Y).trans P.symm)) (Q.trans C.symm)

theorem early (G:Clan z f A B i l x) (O:Outside z f A) (D:Rows54 (Matrix.next z i) U₀ V E₀)
    (K:∀h:F,4≤num z i h V) (Y:y<3^3) (R:r≠0):
    24≤Flow.toll 3 4 z (put i y) 4 r:=by
  let h:=i+(U₀-V)/r
  have N:h≠i:=by simp [h,div_ne_zero (sub_ne_zero.mpr D.diff) R]
  have E:U₀-V=r*(h-i):=by simp [h,mul_div_cancel₀ _ R]
  obtain ⟨v,W,T,F₁⟩:=strike54 G D K R
  change tint 3 4 z (put i v)=V at T
  have P:=one_cost G.node W (i:=i) (G.all _ W) N (r:=r) (U₀:=U₀)
    (by rw [T];exact E)
  have J:=dozen G O D N
  have U:=(G.node.tint.diff (put_lt i Y) (put_lt i W)).mp ((G.all _ Y).trans (G.all _ W).symm)
  have B₁:=toll_ge (put_lt i W) U r
  rw [load_step G.node.good.lip] at B₁
  norm_num only [Nat.reduceAdd] at B₁
  omega

theorem collapse (G:Clan z f A B i l x) (O:Outside z f A):False:=by
  obtain ⟨u,v,e,D,K,_⟩:=large_cells G (Mesh.uniform G)
  obtain ⟨y,Y,C,H⟩:=heavy_pay G D
  have P:=pay G.node.good.lip Y i (by simp:i+1≠i) (by simp:i-1≠i)
    ((show ∀i:F,i+1≠i-1 by decide) i)
  have E:=reach G O D (h:=i+1) (by simp) Y C
  have F₁:=reach G O D (h:=i-1) (by simp) Y C
  have B₁:=early G O D K Y (by decide:(1:F)≠0)
  have B₂:=early G O D K Y (by decide:(2:F)≠0)
  have M:=G.budget.three (put_lt i Y)
  rw [flow_parts] at M
  norm_num only [Nat.reduceAdd,Nat.reducePow,Nat.reduceMul] at P M
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Rim
