import TorusFiveArborFrondEdge
import TorusFiveArborBarrierRate
import TorusFiveArborBarrierCount
namespace Torus.Pencil.Arbor.Depth.Frond
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a d b x y k n t u m j q r e v w D K c : ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l h A B C : F} {f:ℕ → F}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Torus.Chain.Canopy.Last
open Torus.Chain.Divide Torus.Chain.Canopy.Jump Torus.Chain.Canopy.Energy
variable {U:Finset ℕ}

open Torus.Pencil.Arbor.Depth.Fringe
local notation "Trial" => Torus.Pencil.Arbor.Depth.Fringe.Stage

theorem finish (S:Large a K c)
    (E:Barren 3 (d+1) 0 (a+1) (2*(a+1)+c+(d+1)+1) z)
    (L:Locked 3 (a+1) 0 (d+1) z f A) (T:Tint 3 (a+2) 0 z f)
    (P:PartialPrefix 3 (a+2) d z f A) (Q:Gentle (a+1) d z f A):
    groupSize 3 (a+2) f A≤3^(a+1):=by
  by_contra! R
  obtain ⟨i,l,I,V,W⟩:=multiple R
  obtain ⟨x,X,U⟩:=shown V
  obtain ⟨y,Y,Z⟩:=shown W
  have B:=fixed_child E.good T X (show f (put i x)=A from U)
  have C:=fixed_child E.good T Y (show f (put l y)=A from Z)
  have M:Match 3 (a+1) (d+1) z i l:=by
    intro u H v J
    have X₀:=solid_card B
    have Y₀:=solid_card C
    have Q₁:#(strip (a+1) f A i)=3^(a+1):=X₀
    have Q₂:#(strip (a+1) f A l)=3^(a+1):=Y₀
    rw [Density.count] at R
    have R₀:3^(a+1)<∑l:F,#(strip (a+1) f A l):=R
    have H₀:0<3^(a+1):=by positivity
    apply equal_tint (P _ (put_lt i H) (B _ H) _ (put_lt l J) (C _ J))
    exact (charge E.good.lip P Q).color (i:=l) (l:=i) (by omega) R₀ I.symm
      (card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr J,C _ J⟩,rfl⟩⟩)
      (card_pos.mpr ⟨u,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr H,B _ H⟩,rfl⟩⟩)
      (by omega)
  exact (deep_limit M E.good I (by omega) S.kp S.ks S.bound
    (quiet E L T X U) (quiet E L T Y Z)).not_ge S.height

end Torus.Pencil.Arbor.Depth.Frond
