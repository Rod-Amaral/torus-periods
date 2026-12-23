import TorusFiveArborTangentPair
namespace Torus.Pencil.Arbor.Depth.Tangent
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
variable {a₁ r₁ : ZMod p → ZMod p}
local instance : Fact (Nat.Prime 5):=⟨by decide⟩
variable {α β γ ξ η : ZMod p} {g : ℕ → ZMod p → ZMod p}
open Torus.Pencil.Arbor.Depth.Orders
open Torus.Compression.Pivot.Majority.Rays.Fan
local notation "sprig" => Torus.Chain.Canopy.Last.branch
variable {P W : Finset (ZMod p)}
local notation "V5"=>ZMod 5
variable {G:ℕ→ZMod 5→ZMod 5}

theorem triangle (P₀:5≤p) (H:Feasible p (m+2) n z) (K:Prefix p (m+2) (m+1) z)
    (X:x<p^m) (U:¬Blocked m (sprig (paint p (m+1) z) i) x)
    (L:(layout m (paint p (m+1) z) i).card≤2)
    (W:∀A:F,(rays (layout m (paint p (m+1) z)) i A).card≤2):
    Good p (m+1) (m+1) z (put i x):=by
  by_contra M
  obtain ⟨A,α,β,γ,D,E,B,N,J,O⟩:=triples P₀ L X
  obtain ⟨r,R,V⟩:=privatePair H K X U M N.symm (E.trans D.symm)
  obtain ⟨s,T,Y⟩:=privatePair H K X U M J.symm (B.trans D.symm)
  obtain ⟨t,Z,Q⟩:=privatePair H K X U M O.symm (B.trans E.symm)
  have D₁:=separate H (put_lt i X) (mem_rays.mp R).1 O V Y
  have D₂:=separate H (put_lt i X) (mem_rays.mp R).1 J (flip V) Q
  have D₃:=separate H (put_lt i X) (mem_rays.mp T).1 N (flip Y) (flip Q)
  change paint p (m+1) z (put i x) α=A at D
  change paint p (m+1) z (put i x) β=A at E
  rw [D] at R T
  rw [E] at Z
  exact (W A).not_gt (two_lt_card.mpr ⟨r,R,s,T,t,Z,D₁,D₂,D₃⟩)

end Torus.Pencil.Arbor.Depth.Tangent
