import TorusFiveArborJettyPass
namespace Torus.Pencil.Arbor.Depth.Jetty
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

theorem verified:Verified:=fun _ K=>tables K

theorem single (S:Solid 3 1 (f ∘ put i) A) (V:groupSize 3 2 f A=3):fee f A i=0:=by
  rw [row_sum (i:=i) 1 f A zero_ne_one,full_size S] at V
  unfold fee tax
  omega

theorem final_step (H:Feasible 3 2 (2+((d+1)+1)) z) (P:PartialPrefix 3 2 d z f A)
    (Q:Prefix 3 1 d (child z i)) (S:Solid 3 1 (f ∘ put i) A):
    ∃x<3^1,9+fee f A i≤need 2 1 d z (put i x):=by
  by_cases Z:Prefix 3 1 (d+1) (child z i)
  · obtain ⟨B,U⟩:=reduce H.lip P Q S
    obtain ⟨L,x,X,V⟩:=last_flat H (nested P B) U Z
    have :=pass verified H P U X 0
    rw [single U L,Nat.zero_add,show 0+1=1 from rfl] at this
    exact ⟨x,X,by omega⟩
  have K:=signs (H.restrict i) S Q Z
  have V:=K.block H P (fun _ X _ _ Y _=>Q _ X _ Y)
  have X:0<3^1:=by decide
  have W:=put_lt i X
  have F₁:=at_end verified H V Q S W (S _ X)
  have R:=K.raise H.lip
  have U:=signs_toll R P W (S _ X) one_ne_zero
  have J:=signs_toll R P W (S _ X) (by decide:(2:F)≠0)
  refine ⟨0,X,?_⟩
  rw [flow_parts]
  norm_num only [Nat.reduceAdd] at *
  omega

theorem price_all (H:Feasible 3 2 (2+((D+1)+1)) z)
    (Q:Prefix 3 1 D (child z i)) (S:Solid 3 1 (f ∘ put i) A)
    (P:PartialPrefix 3 2 d z f A) (B:b+d=D):
    ∃x<3^1,9+fee f A i≤need 2 (b+1) d z (put i x):=by
  induction b generalizing d A f with
  | zero=>
    rw [zero_add] at B
    subst d
    exact final_step H P Q S
  | succ b ih=>
    have T:Prefix 3 1 d (child z i):=
      fun _ X _ Y=>(pow_dvd_pow _ (by omega:d≤D)).trans (Q _ X _ Y)
    obtain ⟨u,U⟩:=reduce H.lip P T S
    obtain ⟨x,X,V⟩:=ih U (nested P u) (by omega)
    have W:=pass verified H P U X (b+1)
    exact ⟨x,X,by omega⟩

end Torus.Pencil.Arbor.Depth.Jetty
