import TorusFiveArborBranchRayPeakShelf
namespace Torus.Pencil.Arbor.Depth.BranchRay.Peak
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


theorem Shelf.spend (G:Shelf z g) (K:0<matrix g 3 i B)
    (X:x<3^3) (C:g (put i x)=A):
    54 + 2*matrix g 3 i A + 3*need 3 2 5 (child z i) x≤135+2*matrix g 3 i B:=by
  have P₁:=G.toll one_ne_zero (put_lt i X) K
  have P₂:=G.toll (by decide:(2:F)≠0) (put_lt i X) K
  have M:=G.budget.three (put_lt i X)
  rw [flow_parts] at M
  have D:=price_step G.good.lip (agree_digit G.color A) (i:=i) X C 2
  rw [G.sum i] at D
  unfold matrix at *
  norm_num only [Nat.reducePow,Nat.reduceAdd,Nat.reduceMul] at M D P₁ P₂
  omega

theorem Shelf.bound (G:Shelf z g) (K:0<matrix g 3 i B)
    (L:High (matrix (g ∘ put i) 2)<18) (N:9≤matrix g 3 i A):
    87+5*matrix g 3 i A≤135+2*matrix g 3 i B ∧
    63+7*matrix g 3 i A≤135+2*matrix g 3 i B ∧
    (matrix g 3 i A=14 → 14≤matrix g 3 i B):=by
  obtain ⟨_,x,X,C,D,E⟩:=(G.basin i).bill (G.mixed i) L N (G.below i A)
  have U:=G.spend K X C
  unfold matrix at *
  omega

def narrow:List ℕ:=[909,1008,1108,1206,1207,1800,1803]

theorem narrow_num {a b c:ℕ} (T:a+b+c=27)
    (K:100*max a (max b c)+min a (min b c)∈chart)
    (V:max a (max b c)<18 → ∀x:ℕ,x=a ∨ x=b ∨ x=c → 0<x →
      87+5*max a (max b c)≤135+2*x ∧ 63+7*max a (max b c)≤135+2*x ∧
      (max a (max b c)=14 → 14≤x)):
    100*max a (max b c)+min a (min b c)∈narrow:=by
  let h:=max a (max b c)
  have K₁:∀n∈chart,n∈narrow ∨ n∈([1203,1204,1205,1302,1304,1305,1306,1400,1401,1404,1405]:List ℕ):=by decide
  rcases K₁ _ K with E|E
  · exact E
  have F₁:∀n∈([1203,1204,1205,1302,1304,1305,1306,1400,1401,1404,1405]:List ℕ),
      1203≤n ∧ n≤1405 ∧ (n≤1205 ∨ 1302≤n ∧ n≤1306 ∨ 1400≤n):=by decide
  obtain ⟨L₁,L₂,L₃⟩:=F₁ _ E
  have L:h<18:=by omega
  have Q (x:ℕ) (D:x=a ∨ x=b ∨ x=c) :=V L x D
  have Q₁:=Q a (.inl rfl)
  have Q₂:=Q b (.inr (.inl rfl))
  have Q₃:=Q c (.inr (.inr rfl))
  exfalso
  omega

theorem Shelf.narrow (G:Shelf z g) (i:F):
    let M:=matrix (g ∘ put i) 2
    100*High M+Low M∈Peak.narrow:=by
  intro M
  have H:=G.basin i
  have K:=G.mixed i
  have E:sumcol M 0+sumcol M 1+sumcol M 2=27:=by
    simp only [←matrix_sum,M];exact col_sum (g ∘ put i) 3
  apply narrow_num E (H.profile K).1
  intro L x V N
  obtain ⟨u,Q⟩:=getHigh M
  have W:9≤High M:=(H.limits K).1
  have J (v:F):sumcol M v=matrix g 3 i v:=(matrix_sum _ 2 v).symm
  have D:High M=matrix g 3 i u:=Q.trans (J _)
  rw [D] at W
  change 87+5*High M≤135+2*x ∧ 63+7*High M≤135+2*x ∧ (High M=14 → 14≤x)
  rw [D]
  rcases V with rfl|rfl|rfl <;> rw [J] at N ⊢ <;> exact G.bound N L W

end Torus.Pencil.Arbor.Depth.BranchRay.Peak
