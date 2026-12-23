import TorusFiveArborBranchRaySummitNine
namespace Torus.Pencil.Arbor.Depth.BranchRay.Summit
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


theorem price_full (H:Lip 3 z) (P:Prefix 3 (m+1) D z)
    (X:x<3^m) (i:F) (b:ℕ):
    2*3^m+3*need m b D (child z i) x≤need (m+1) b D z (put i x):=by
  let c:ℕ→F:=fun _=>0
  have K:Solid 3 (m+1) c 0:=fun _ _=>rfl
  have J:Solid 3 m (c ∘ put i) 0:=fun _ _=>rfl
  have L:PartialPrefix 3 (m+1) D z c 0:=fun u U _ v V _=>P u U v V
  have T:=price_step H L (i:=i) X rfl b
  rw [full_size K,full_size J,pow_succ'] at T
  omega

theorem ladder (H:Feasible 3 (m+2) (m+2+(b+(t+2)+1)) z)
    (P:Prefix 3 (m+2) (t+1+m) z):
    ∃y<3^(m+2),(5+6*m)*3^m≤need (m+2) b (t+2) z y:=by
  induction m generalizing z with
  | zero=>simpa using nine H P
  | succ m ih=>
    have H₁:Feasible 3 (m+2+1) (m+2+(b+(t+2)+1)+1) z:=by
      rwa [show m+2+(b+(t+2)+1)+1=m+1+2+(b+(t+2)+1) by omega]
    obtain ⟨y,Y,K⟩:=ih (H₁.restrict 0) (P.down H.lip 0)
    have Q:Prefix 3 (m+2+1) (t+2) z:=fun _ U _ V=>
      (pow_dvd_pow _ (by omega:t+2≤t+1+(m+1))).trans (P _ U _ V)
    have L:=price_full H.lip Q Y 0 b
    refine ⟨_,put_lt 0 Y,?_⟩
    apply le_trans _ L
    rw [show (5+6*(m+1))*3^(m+1)=2*3^(m+2)+3*((5+6*m)*3^m) by ring]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ K) _

theorem forbid (H:Feasible 3 3 11 z)
    (K:∀y<3^3,need 3 3 4 z y≤32):¬Prefix 3 3 4 z:=by
  intro P
  obtain ⟨y,Y,D⟩:=ladder (m:=1) (t:=2) (b:=3) H P
  exact (by decide:¬(5+6*1)*3^1≤32) (D.trans (K _ Y))

theorem mixed (G:Basin z g):Peak.Mixed g:=by
  intro u S
  apply forbid G.good (fun y Y=>(G.low _ Y).trans (by decide))
  exact fun _ U _ V=>(G.color.diff U V).mp ((S _ U).trans (S _ V).symm)

end Torus.Pencil.Arbor.Depth.BranchRay.Summit
