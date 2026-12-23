import TorusFiveArborBranchRayValeFace
namespace Torus.Pencil.Arbor.Depth.BranchRay.Vale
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
open Torus.Pencil.Arbor.Depth.BranchRay.Zebra
variable {C:F}
variable {α₀ β₀ χ₀ : ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Prism


set_option maxHeartbeats 800000
theorem flat {s:ℕ} (P:∀r:F,r≠0 → ∀h:F,Matrix.diagonal M h r≤s)
    (Q:∀j:F,M j 0+M j 1+M j 2=s) (i l u:F):M i u=M l u:=by
  have P₁:=P 1 one_ne_zero 0;have P₂:=P 1 one_ne_zero 1;have P₃:=P 1 one_ne_zero 2
  have P₄:=P 2 (by decide) 0;have P₅:=P 2 (by decide) 1;have P₆:=P 2 (by decide) 2
  have Q₁:=Q 0;have Q₂:=Q 1;have Q₃:=Q 2
  simp only [Matrix.diagonal,zero_add,sub_self,show (0:F)-1=2 by decide,show (0:F)-2=1 by decide,
    show (1:F)+1=2 by decide,show (1:F)+2=0 by decide,show (2:F)+1=0 by decide,
    show (2:F)+2=1 by decide,show (2:F)-1=1 by decide,show (1:F)-2=2 by decide]
    at P₁ P₂ P₃ P₄ P₅ P₆
  have V (j t:F):M j t=M 0 t:=by
    rcases Torus.Pencil.Trio.cases3 j with rfl|rfl|rfl <;>
      rcases Torus.Pencil.Trio.cases3 t with rfl|rfl|rfl <;> omega
  exact (V _ _).trans (V _ _).symm


theorem Island.face (G:Island (m+1) f A l) (H:Feasible 3 (m+2) (n+1) z)
    (T:Tint 3 (m+2) d z f) (I:i≠l) (R:r≠0):
    Face m n d z f A (A+r*(l-i)) i l r:=by
  refine ⟨H,T,G.outer i I,I.symm,G.inner _ ?_,R,by ring⟩
  exact ne_of_apply_ne (fun t:F=>t-A) (by simpa using mul_ne_zero R (sub_ne_zero.mpr I.symm))

theorem Island.flat (G:Island (m+1) f A l) (H:Feasible 3 (m+2) (n+1) z)
    (T:Tint 3 (m+2) d z f) (I:i≠l) (u j h:F):
    matrix (above d z i) m j u=matrix (above d z i) m h u:=
  Vale.flat (fun _ R=>(G.face H T I R).diagonal) (fun _=>col_sum _ _) j h u

theorem Island.linear (G:Island (m+1) f A l) (H:Feasible 3 (m+2) (n+1) z)
    (T:Tint 3 (m+2) d z f) (I:i≠l) (R:r≠0) (u h:F):
    matrix (above d z i) m h u+Matrix.rays (matrix (above d z i) m) h u r=3^m:=by
  rw [Matrix.rays,G.flat H T I (u+r) _ h,G.flat H T I (u-r) _ h,←add_assoc]
  exact three_labels (above d z i ∘ put h) m u R

theorem Island.trade (G:Island (m+1) f A l) (H:Feasible 3 (m+2) (n+1) z)
    (T:Tint 3 (m+2) d z f) (I:i≠l) (R:r≠0) (X:x<3^m) (h:F):
    groupSize 3 (m+1) (f ∘ put l) (A+r*(l-i))+9*load m d r (child (child z i) h) x≤
      3*matrix (above d z i) m h (above d z i (put h x)):=by
  have K:=G.face H T I R
  have P:=K.restrict (put_lt h X)
  rw [load_step K.good.lip,pow_succ'] at P
  have Q:=G.linear H T I R (above d z i (put h x)) h
  have C:Matrix.rays (matrix (above d z i) m) h (above d z i (put h x)) r ≤
      cross m d r (child z i) h x:=cross_two K.color X rfl r
  omega

theorem Island.strict (G:Island (m+1) f A l) (H:Feasible 3 (m+2) (n+1) z)
    (T:Tint 3 (m+2) d z f) (I:i≠l) (R:r≠0) (X:x<3^m) (h:F):
    3*load m d r (child (child z i) h) x<matrix (above d z i) m h (above d z i (put h x)):=by
  obtain ⟨y,Y,U⟩:=(G.face H T I R).trit
  have K:0<groupSize 3 (m+1) (f ∘ put l) (A+r*(l-i)):=card_pos.mpr
    ⟨_,mem_filter.mpr ⟨mem_range.mpr Y,U⟩⟩
  have :=G.trade H T I R X h
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Vale
