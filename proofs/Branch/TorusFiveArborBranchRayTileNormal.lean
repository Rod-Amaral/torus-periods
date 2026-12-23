import TorusFiveArborBranchRayTileNarrow
namespace Torus.Pencil.Arbor.Depth.BranchRay.Tile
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

def shape441 (a c e k u:F):ℕ:=
  if u=a then (if k=e then 0 else 2) else if u=c then
    (if k=e then 1 else 0) else (if k=e then 2 else 1)

structure Rows (g:ℕ→F) (a c e:F→F):Prop where
  diff:∀h:F,a h≠c h
  shape:∀h k u:F,matrix (g ∘ put h) 1 k u=shape441 (a h) (c h) (e h) k u

set_option synthInstance.maxSize 5000
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem single_table:∀a b c d e f:F,let A:=tri a b c
    let B:=tri d e f
    let M:=fun j=>count (A j) (B j)
    (∀j u:F,M j u≤2) →
    ∀C:F,(∀u:F,sumcol M u=if u=C then 1 else 4) →
      ∃u v:F,u≠C ∧ ∀j k:F,M j k=shape441 u C v j k:=
  by decide +kernel

theorem build (G:Clan z f A B i l x) (Y:∀h u:F,matrix (Matrix.next z i) 2 h u=
    if u=E₀ h then 1 else 4):
    ∃a e:F→F,Rows (Matrix.next z i) a E₀ e:=by
  have K (h:F):∃a e:F,a≠E₀ h ∧ ∀j k:F,matrix (Matrix.next z i ∘ put h) 1 j k=
      shape441 a (E₀ h) e j k:=by
    obtain ⟨a,b,K⟩:=row_data (G.good.restrict h) (G.color.down G.good.lip h)
    have D:=single_table (a 0) (a 1) (a 2) (b 0) (b 1) (b 2)
    rw [tri_eta,tri_eta] at D
    dsimp only at D
    have L (j u:F):count (a j) (b j) u=matrix (Matrix.next z i ∘ put h) 1 j u:=
      congrFun (congrFun K.symm j) u
    simp only [←K,L] at D
    apply D (G.rows h).2.1 (E₀ h)
    intro u
    rw [←matrix_sum]
    exact Y h u
  choose a e H D using K
  exact ⟨a,e,H,D⟩

theorem Rows.tall (D:Rows g a₁ a₂ E₀) (h:F):Tall g h (a₁ h):=
  ⟨E₀ h,fun _ K=>by rw [D.shape,shape441,ite_eq_left rfl,ite_eq_right K]⟩

structure At (g:ℕ→F) (h u:F) (x:ℕ):Prop where
  lt:x<3^3
  index:(x:F)=h
  color:g x=u

theorem Rows.point (D:Rows g a₁ a₂ E₀) (h u:F):∃y:ℕ,At g h u y:=by
  let k:=if u=a₁ h then E₀ h+1 else E₀ h
  have H:0<(part g h k u).card:=by
    rw [part_count,D.shape]
    by_cases V:u=a₁ h
    · simp [shape441,k,V]
    simp [shape441,k,V]
    split <;> decide
  obtain ⟨y,Y⟩:=card_pos.mp H
  exact ⟨y,(part_info Y).1,part_index Y,(part_info Y).2.1⟩
end Torus.Pencil.Arbor.Depth.BranchRay.Tile
