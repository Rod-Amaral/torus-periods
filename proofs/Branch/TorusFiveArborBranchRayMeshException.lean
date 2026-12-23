import TorusFiveArborBranchRayMeshTrace
namespace Torus.Pencil.Arbor.Depth.BranchRay.Mesh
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

theorem fixed441 (G:Clan z f A B i l x) (G':Clan z f A B h l x) (N:h≠i)
    (R:r≠0) (E:A-B=r*(i-l)):cyclic441 (matrix (Matrix.next z i) 2) 0:=by
  rcases three_cases G R E with ⟨H,_⟩|⟨H,_⟩|⟨⟨u,M⟩,_⟩
  · obtain ⟨y,Y,C⟩:=other G H N
    exact (G.node.ne ((G'.all _ Y).symm.trans C)).elim
  · exact H
  obtain ⟨a,e,D⟩:=build G (E₀:=fun j=>u-r*j) M
  choose v W using D.point
  have K:=moment G R E D (notice G R E M) W 1
  have J:=single G W (V:=0) K (fun j _=>rotating G G' N R M W 1 j)
  rw [rotating G G' N R M W 1 0,sub_self,mul_one] at J
  exact (R J.symm).elim

theorem all_loss (G:Clan z f A B i l x) (G':Clan z f A B h l x) (N:h≠i) (k:F):
    short z f A i l k≠0:=by
  intro T
  let r:=(A-B)/(i-l)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr G.node.ne) (sub_ne_zero.mpr G.ne.symm)
  have E:A-B=r*(i-l):=(div_mul_cancel₀ _ (sub_ne_zero.mpr G.ne.symm)).symm
  obtain ⟨u,M⟩:=fixed441 G G' N R E
  obtain ⟨a,e,D⟩:=build G (E₀:=fun j=>u-(0:F)*j) M
  choose v W using D.point
  have F₁ (u':F) (j:F):num z i j u'=if u'=u then 1 else 4:=by rw [num,M,zero_mul,sub_zero]
  have L (j u':F) (K:u'≠k):tint 3 4 (child z i) (v j u')=tint 3 4 (child z i) (v 0 u'):=by
    let d:=(k-u')/(l-i)
    have V:d≠0:=div_ne_zero (sub_ne_zero.mpr K.symm) (sub_ne_zero.mpr G.ne)
    apply still G G' N (F₁ u') (fun j=>W j u') V _ j
    rw [show u'+d*(l-i)=k by rw [show d*(l-i)=k-u' from div_mul_cancel₀ _ (sub_ne_zero.mpr G.ne)];ring]
    exact T
  apply no_affine G G' N (F₁ k) (v₂:=fun j=>v j k) (fun j=>W j k) R
  intro j
  exact single G W (moment G R E D (notice G R E M) W j) (L j)

theorem required (G:Clan z f A B i l x) (G':Clan z f A B h l x) (N:h≠i):
    ∃u:F,∀w:F,cells z f A l w=if w=u then 2 else 11:=by
  let r:=(A-B)/(i-l)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr G.node.ne) (sub_ne_zero.mpr G.ne.symm)
  have E:A-B=r*(i-l):=(div_mul_cancel₀ _ (sub_ne_zero.mpr G.ne.symm)).symm
  obtain ⟨u,M⟩:=fixed441 G G' N R E
  refine ⟨u,?_⟩
  intro w
  have K:=short_full G G' N (all_loss G G' N) w
  have L (j:F):num z i j w=if w=u then 1 else 4:=by rw [num,M,zero_mul,sub_zero]
  rw [count_cell G L] at K
  split_ifs at K ⊢ <;> omega
end Torus.Pencil.Arbor.Depth.BranchRay.Mesh
