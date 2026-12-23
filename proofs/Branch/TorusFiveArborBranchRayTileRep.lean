import TorusFiveArborBranchRayTileDiag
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

def pivot (E:F→F) (h:F):ℤ:=(h.val:ℤ)+3^1*(E h).val

theorem pivot_mod (E:F→F) (h:F):((pivot E h):F)=h:=by
  simp [pivot,show (3:F)=0 by decide]

theorem source (G:Clan z f A B i l x) (Y:y∈part (Matrix.next z i) h (E₀ h) g₀)
    (W:At (Matrix.next z i) h g₀ w) (q:ℕ):
    Slot z i q y w h (E₀ h):=by
  apply Int.ModEq.trans _ (self_slot Y z i q)
  rw [Int.modEq_iff_dvd,sub_sub_sub_cancel_right]
  exact agree G W.lt (part_info Y).1 (W.index.trans (part_index Y).symm)
    (W.color.trans (part_info Y).2.1.symm)

def Along (z:ℕ→ℤ) (i:F) (q:ℕ) (E:F→F) (j h:F) (u v:ℕ):Prop:=
  fits 3 2 3 q (pivot E j-pivot E h) (child z i u-child z i v)

theorem one_along (G:Clan z f A B i l x) (R:r≠0) (E:A-B=r*(i-l))
    (D:Rows (Matrix.next z i) a₁ a₂ E₀)
    (J:Function.Injective (fun j:F=>a₂ j-r*j))
    (L:α+r*h₀=a₁ h₀) {v₂:F→ℕ}
    (W:∀j:F,At (Matrix.next z i) j (α+r*j) (v₂ j))
    (T:Walk z i l x q (v₂ 0)) (h:F):
    Along z i q E₀ h₀ h (v₂ h₀) (v₂ h):=by
  by_cases N:h=h₀
  · subst h;simp [Along,fits]
  have K:0<(part (Matrix.next z i) h (E₀ h) (α+r*h)).card:=by
    rw [part_count,D.shape,shape441,ite_eq_right (sparse G R E D L N)]
    split <;> simp
  obtain ⟨y,Y⟩:=card_pos.mp K
  obtain ⟨H,C,_⟩:=part_info Y
  obtain ⟨q',Q,P,T'⟩:=start G R E H
  have V:=source G Y (W h) q'
  have I:(q':F)≠0:=by rwa [Q]
  have F₁:Matrix.next z i y=α+(q':F)*y:=by rw [part_index Y,Q,C]
  have F₂ (j:F):At (Matrix.next z i) j (α+(q':F)*j) (v₂ j):=by rw [Q];exact W j
  obtain ⟨k,K₁,K₂,F₃⟩:=total_at G H I T' F₁ F₂ V
  rw [Q] at F₃
  have O:=K₂ h₀
  rw [hole G R E D J L N K₁ F₃] at O
  have M:=Int.ModEq.sub O V
  rw [sub_sub_sub_cancel_right,←mul_sub,sub_sub_sub_cancel_right] at M
  have S:=same_diag G H (W 0).lt Q (by rw [(W 0).color,C,part_index Y,(W 0).index];ring) P T
  exact change_slope (j:=0) (s:=2) (by simp) M S
end Torus.Pencil.Arbor.Depth.BranchRay.Tile
