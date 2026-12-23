import TorusFiveArborBranchRayMeshOther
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

def short (z:ℕ→ℤ) (f:ℕ→F) (A i l u:F):ℕ:=cells z f A i u-cells z f A l u

theorem short_all (G:Clan z f A B i l x) (G':Clan z f A B h l x) (N:h≠i):
    total3 (short z f A i l)≤3:=by
  obtain ⟨K,_,_,U⟩:=pair G G' N
  have P:=cells_total z f A i
  rw [full_size G.all] at P
  rw [←cells_total z] at K
  have :=U 0;have :=U 1;have :=U 2
  unfold total3 short
  norm_num at P
  omega

theorem short_one (G:Clan z f A B i l x) (G':Clan z f A B h l x) (N:h≠i) (u:F):
    short z f A i l u≤3:=by
  have K:=short_all G G' N
  unfold total3 at K
  rcases Torus.Pencil.Trio.cases3 u with rfl|rfl|rfl <;> omega

theorem short_full (G:Clan z f A B i l x) (G':Clan z f A B h l x) (N:h≠i)
    (Q:∀u:F,short z f A i l u≠0):
    ∀u:F,cells z f A l u+1=cells z f A i u:=by
  have K:=short_all G G' N
  unfold total3 short at K
  unfold short at Q
  have :=Q 0;have :=Q 1;have :=Q 2
  intro u
  rcases Torus.Pencil.Trio.cases3 u with rfl|rfl|rfl <;> omega

theorem all_orders (g:F→ℕ) (u v w:F) (P:v≠u) (Q:w≠u) (T:v≠w):
    g u+g v+g w=total3 g:=by
  have C:({u,v,w}:Finset F)=univ:=(show ∀u v w:F,v≠u → w≠u → v≠w →
    ({u,v,w}:Finset F)=univ by decide) u v w P Q T
  have K:=sum3 g
  rw [←C,sum_insert (by simp [P.symm,Q.symm]:u∉({v,w}:Finset F)),sum_pair T,←add_assoc] at K
  exact K

theorem cap (G:Clan z f A B i l x) (G':Clan z f A B h l x) (N:h≠i)
    (R:r≠0) (Y:y<3^3) (C:Matrix.next z i y=U₀):
    3*load 3 4 r (child z i) y <
      cells z f A i U₀+short z f A i l (U₀+r*(l-i)):=by
  let v:=U₀+r*(l-i)
  let w:=U₀+r*(h-i)
  have L:v≠U₀:=by simp [v,mul_ne_zero R (sub_ne_zero.mpr G.ne)]
  have M:w≠U₀:=by simp [w,mul_ne_zero R (sub_ne_zero.mpr N)]
  have J:v≠w:=by
    intro W
    exact G'.ne (sub_left_inj.mp (mul_left_cancel₀ R (add_left_cancel W)))
  have P:=costs G.node Y (i:=i) (G.all _ Y) C G.ne N G'.ne
    (r:=r) (U₀:=v) (W:=w) (by simp [v]) (by simp [w])
  have K:=G.node.margin 4 (by decide) (by decide) r R _ (put_lt i Y) (G.all _ Y)
  rw [load_step G.node.good.lip] at K
  rw [←(pair G G' N).2.2.1] at P
  have H:=all_orders (cells z f A i) U₀ v w L M J
  rw [total3,cells_total,full_size G.all] at H
  change _<cells z f A i U₀+short z f A i l v
  unfold short
  norm_num at H K
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Mesh
