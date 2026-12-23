import TorusFiveArborBranchRayApexLine
namespace Torus.Pencil.Arbor.Depth.BranchRay.Apex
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

def Separate (z:ℕ→ℤ) (i:F) (q:ℕ):Prop:=
  ∀u<3^2,∀v<3^2,fits 3 3 2 q ((put i v:ℤ)-put i u)
    (z (put i v)-z (put i u)) → v=u

theorem Block.partial (G:Block z f A B i l x) (Y:y<3^2) (W:w<3^2) (q:ℕ):
    fits 3 2 3 q ((put i (put h w):ℤ)-put i (put h y))
      (z (put i (put h w))-z (put i (put h y))):=by
  rw [fits,Int.modEq_iff_dvd,dx,dx,dy G.node.good.lip]
  apply dvd_sub
  · rw [show 2+3=3+2 by decide,pow_add _ 3 2,mul_assoc,pow_two,←mul_assoc (↑(3:ℕ):ℤ)]
    exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  rw [show 2+3=4+1 by decide,pow_succ']
  exact mul_dvd_mul_left _ (G.constant _ (put_lt h Y) _ (put_lt h W))

theorem Block.full (G:Block z f A B i l x) (Y:y<3^2) (W:w<3^2)
    (P:fits 3 3 2 q ((put h w:ℤ)-put h y)
      (lower z i (put h w)-lower z i (put h y))):
    fits 3 4 3 q ((put i (put h w):ℤ)-put i (put h y))
      (z (put i (put h w))-z (put i (put h y))):=by
  rw [fits,dx,G.diff (put_lt (a:=2) h Y) (put_lt (a:=2) h W)]
  convert (Int.ModEq.mul_left' P (c:=9)) using 1 <;> ring

theorem Block.separation (G:Block z f A B i l x) (R:r≠0) (E:A-B=r*(i-l)) (h:F):
    ∃q:ℕ,(q:F)=r ∧ Separate (lower z i) h q:=by
  have K (u:ℕ) (U:u<3^2):=aim G.node.tint (I:=i) (L:=l)
    (put_lt h U) G.ext (G.all _ (put_lt h U)) G.opp E G.ne
  obtain ⟨q,_,Q,T⟩:=Sector.extend (K 0 (by decide)).1 (K 0 (by decide)).2 (by decide:0<2)
  refine ⟨q,Q,?_⟩
  intro u U v Y P
  obtain ⟨q',_,Q',L⟩:=Sector.extend (K u U).1 (K u U).2 (by decide:0<4)
  have Z:fits 3 2 3 q ((put i (put h u):ℤ)-put l x) (z (put i (put h u))-z (put l x)):=by
    simpa only [fits,←mul_add,sub_add_sub_cancel] using
      Int.ModEq.add (G.partial (h:=h) (by decide:0<3^2) U q) T
  have H:=precise (K u U).1 Z (trim L (by decide:2≤4))
  have C:(3:ℤ)^2∣(put i (put h v):ℤ)-put i (put h u):=by
    rw [dx,dx,pow_two,←mul_assoc]
    exact dvd_mul_right _ _
  have M:=change_slope (j:=2) (s:=2) C (G.full U Y P) H
  have B₁:fits 3 4 3 q' ((put i (put h v):ℤ)-put l x)
      (z (put i (put h v))-z (put l x)):=by
    simpa only [fits,←mul_add,sub_add_sub_cancel] using Int.ModEq.add M L
  have B₂:=Torus.Pencil.unique (d:=3) G.node.good.free (put_lt l G.ext)
    (t:=q') (by rw [Q'];exact R)
  have N (u:ℕ) (U:u<3^2):put l x≠put i (put h u):=by
    intro W
    exact (K u U).1.2 (by rw [W,sub_self];exact dvd_zero _)
  rw [←card_filter] at B₂
  apply put_injective h
  apply put_injective i
  apply card_le_one.mp B₂
  · exact mem_filter.mpr ⟨mem_range.mpr (put_lt i (put_lt h Y)),N _ Y,B₁⟩
  exact mem_filter.mpr ⟨mem_range.mpr (put_lt i (put_lt h U)),N _ U,L⟩
end Torus.Pencil.Arbor.Depth.BranchRay.Apex
