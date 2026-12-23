import TorusFiveArborHorizonSeats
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

def outsideTags (p m:ℕ) [Fact p.Prime] (i:ZMod p):Finset ℕ:=
  range (p^(m+1)) \ tags p m i

def awaySize (p m:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (A i:ZMod p):ℕ:=
  ∑x∈outsideTags p m i,#(pool p (m+1) z A x)

def insideSize (p m:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (A i:ZMod p):ℕ:=
  ∑x∈tags p m i,#(pool p (m+1) z A x)

def totalSize (p m:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (A:ZMod p):ℕ:=
  ∑x∈range (p^(m+1)),#(pool p (m+1) z A x)

theorem row_split (m:ℕ) (z:ℕ→ℤ) (A i:F):
    awaySize p m z A i+insideSize p m z A i=totalSize p m z A:=
  sum_sdiff (tags_in i m)

theorem others (Y:y∈outsideTags p m i):(y:F)≠i:=by
  obtain ⟨R,J⟩:=mem_sdiff.mp Y
  obtain ⟨l,u,U,rfl⟩:=breakdown (mem_range.mp R)
  rw [put_cast]
  intro E
  subst l
  exact J (mem_image.mpr ⟨u,mem_range.mpr U,rfl⟩)

theorem total_row (z:ℕ→ℤ) (A i:F) (m:ℕ):
    insideSize p m z A i≤p^(m+1):=by
  have K:=sum_le_sum (s:=tags p m i)
    (f:=fun x=>#(pool p (m+1) z A x)) (g:=fun _=>p)
    (fun x _=>(card_le_univ _).trans_eq (ZMod.card p))
  rw [sum_const,tags_size,smul_eq_mul,←pow_succ] at K
  exact K

end

end Torus.Pencil.Arbor.Depth.Horizon
