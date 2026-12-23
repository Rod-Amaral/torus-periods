import TorusFiveArborHorizonSeal
import TorusFiveArborBarrierShut
namespace Torus.Pencil.Arbor.Depth.Horizon
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a d b x y k n t u m j q r e v w : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l h ρ σ A B : ZMod p}
variable {f : ℕ → ZMod p}
local notation "F" => ZMod p
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Torus.Chain.Canopy.Last

variable {S : ZMod p → Finset (ZMod p)} {C D : ZMod p}
variable {α β γ ξ η : ZMod p} {g : ℕ → ZMod p → ZMod p}
open Torus.Pencil.Arbor.Depth.Orders
open Torus.Compression.Pivot.Majority.Rays.Fan
local notation "sprig" => Torus.Chain.Canopy.Last.branch
variable {P W : Finset (ZMod p)}
open Torus.Pencil.Arbor.Depth.Tangent
open Torus.Pencil.Arbor.Depth.Cluster

open Torus.Pencil.Arbor.Depth.Narrow
variable {v₁ v₂ v₃ : ZMod p → ZMod p}
open Torus.Chain.Canopy Torus.Compression.Pivot.Majority.Rays.Fan.Tall
open Torus.Pencil.Arbor.Depth.Harbor

noncomputable section

theorem Table.entire (T:Table p (m+1) z A B):
    totalSize p m z A+totalSize p m z B=p*p^(m+1):=by
  unfold totalSize
  rw [←sum_add_distrib]
  calc
    _ =∑_∈range (p^(m+1)),p:=sum_congr rfl fun _ Y=>T.sum (mem_range.mp Y)
    _ = _:=by simp [mul_comm]

theorem Table.row (T:Table p (m+1) z A B) (i:F):
    insideSize p m z A i+insideSize p m z B i=p^(m+1):=by
  unfold insideSize
  rw [←sum_add_distrib]
  calc
    _ =∑_∈tags p m i,p:=sum_congr rfl fun _ Y=>T.sum (mem_range.mp (tags_in _ _ Y))
    _ = _:=by simp [tags_size,pow_succ]

theorem Table.complement (T:Table p (m+1) z A B) (i:F):
    awaySize p m z A i+awaySize p m z B i+p^(m+1)=p*p^(m+1):=by
  have :=T.entire
  have :=T.row i
  have :=row_split m z A i
  have :=row_split m z B i
  omega

theorem Table.more (T:Table p (m+1) z A B):
    p*p^(m+1)<2*totalSize p m z A ∨ p*p^(m+1)<2*totalSize p m z B:=by
  have :=T.entire
  have O:Odd p:=(prime p).odd_of_ne_two (by have:=T.size;omega)
  obtain ⟨k,K⟩:=O.mul (show Odd (p^(m+1)) from O.pow)
  omega

theorem in_tag (X:x<p^(m+1)):x∈tags p m (x:F):=by
  obtain ⟨l,u,U,rfl⟩:=breakdown X
  rw [put_cast]
  exact mem_image.mpr ⟨_,mem_range.mpr U,rfl⟩

end

end Torus.Pencil.Arbor.Depth.Horizon
