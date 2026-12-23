import TorusFiveArborBranchRaySummitObstruction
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


theorem vary (H:Feasible 3 a (2*a+t) z) (J:j+3≤a)
    (P:Prefix 3 a (t+1+j) z) (X:x<3^a):
    ∃y:ℕ,y<3^a ∧ (3:ℤ)^j∣(y:ℤ)-x ∧ ¬(3:ℤ)^(a+t-1)∣z y-z x:=by
  let b:=a-(j+3)
  have A:b+2+j+1=a:=by omega
  have B:b+2+j+1+(b+(t+2+j)+1)=2*a+t:=by omega
  have C:t+2+b+j=a+t-1:=by omega
  have H₁:Feasible 3 (b+2+j+1) (b+2+j+1+(b+(t+2+j)+1)) z:=by rwa [B,A]
  have P₁:Prefix 3 (b+2+j+1) (t+1+j) z:=by rwa [A]
  have X₁:x<3^(b+2+j+1):=by rwa [A]
  have Q:=obstruction H₁ P₁ X₁
  rwa [A,C] at Q

theorem dense729 (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (D:64≤groupSize 3 4 ((f ∘ put i) ∘ put h) A)
    (S:Solid 3 3 (((f ∘ put i) ∘ put h) ∘ put o) A) (x:ℕ):
    ∃y<3^3,¬(3:ℤ)^7∣z (put i (put h (put o y)))-z (put i (put h (put o x))):=by
  have V:=H.restrict i
  have Q:=T.down H.lip i
  have Z:=steep (V.restrict h) (Flow.level729 H (prefix_tint T) i h)
    (Q.down V.lip h) S D
  by_contra! L
  have C (y:ℕ) (Y:y<3^3):(3:ℤ)^4∣child (child (child z i) h) o y-child (child (child z i) h) o x:=by
    have P:=L _ Y
    rw [dy H.lip,dy V.lip,dy (V.restrict h).lip] at P
    norm_num at P ⊢
    omega
  apply Z
  intro u U v Y
  have :=dvd_sub (C _ Y) (C _ U)
  rwa [sub_sub_sub_cancel_right] at this

end Torus.Pencil.Arbor.Depth.BranchRay.Summit
