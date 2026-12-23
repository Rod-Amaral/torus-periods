import TorusFiveArborSpirePressure
namespace Torus.Pencil.Arbor.Depth.Spire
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
open Torus.Pencil.Arbor.Depth.Survey
open Torus.Pencil.Arbor.Depth.Screen
open Torus.Pencil.Arbor.Depth.BranchRay.Vale
open Torus.Pencil.Arbor.Depth.BranchRay.Prism
open Zebra (pocket pocket_info pocket_size track)
variable {C₀: F} {j₀ D₀ : ℕ}
open Torus.Pencil.Arbor.Depth.Confluence
variable {C₁:F} {k₁ k₂:ℕ}

variable {E:F→ℕ}
open Torus.Pencil.Arbor.Depth.Orchard
open Torus.Pencil.Arbor.Depth.Jetty
variable {N₀ T₀ K₀ B₀:ℕ}

theorem advance (G:Layer m b D z f) (S:Pressure m D c (child z i) (f ∘ put i) A)
    (K:groupSize 3 m (f ∘ put i) A=k)
    (L:j<k) (U:∀l:F,j≤groupSize 3 m (f ∘ put l) A)
    (Y:5*3^m≤3*c+(k+j))
    (Z:5*3^m<3*c+(k+j) ∨ ∀d:ℕ,m<d → d<D → ∀r:F,r≠0 →
      ∀x<3^(m+1),f x=A → load (m+1) d r z x<k+j)
    (P:PartialPrefix 3 (m+1) d z f A) (B:m<d) (V:d<D):
    PartialPrefix 3 (m+1) (d+1) z f A:=by
  obtain ⟨x,X,C,W⟩:=S.high
  let q:=D-d
  have E:d+q=D:=by omega
  have J:=limit G (q:=q+1) (put_lt i X) B (by omega)
  have Q:PartialPrefix 3 m d (child z i) (f ∘ put i) A:=
    fun _ X C _ U K=>(pow_dvd_pow _ V.le).trans (S.agree _ X C _ U K)
  have H:c≤need m q (d+1) (child z i) x:=
    W.trans (tail_charge (by omega) V _ _ _)
  apply Confluence.gather G.good.lip P Q X C K L U _ H (J.trans Y)
  rcases Z with Z|Z
  · intro r R y M F₁
    have N:=(surcharge G.good.lip P (i:=i) X C q).1
    have T:=toll_ge M (P _ (put_lt i X) C _ M F₁) r
    rw [flow_parts] at J
    rcases (show ∀r:F,r≠0 → r=1 ∨ r=2 by decide) r R with rfl|rfl <;>omega
  exact Z _ B V

theorem climb (G:Layer m b D z f) (S:Pressure m D c (child z i) (f ∘ put i) A)
    (K:groupSize 3 m (f ∘ put i) A=k)
    (L:j<k) (U:∀l:F,j≤groupSize 3 m (f ∘ put l) A)
    (Y:5*3^m≤3*c+(k+j))
    (Z:5*3^m<3*c+(k+j) ∨ ∀d:ℕ,m<d → d<D → ∀r:F,r≠0 →
      ∀x<3^(m+1),f x=A → load (m+1) d r z x<k+j)
    (J:m<D) (R:K₀+k≤3*c+groupSize 3 (m+1) f A):
    Pressure (m+1) D K₀ z f A:=by
  have chain (d:ℕ) (B:m<d) (V:d≤D):PartialPrefix 3 (m+1) d z f A:=by
    induction d,B using Nat.le_induction with
    | base=>exact agree_digit G.tint A
    | succ d B ih=>exact advance G S K L U Y Z (ih (by omega)) B V
  have P:=chain D J le_rfl
  obtain ⟨x,X,C,W⟩:=S.high
  have :=price_step G.good.lip P (i:=i) X C 1
  exact ⟨P,_,put_lt i X,C,by omega⟩

end Torus.Pencil.Arbor.Depth.Spire
