import TorusFiveArborTangentHoles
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

theorem route (L:∀i:V5,3≤(layout m G i).card) (B:∃i:V5,marked m G i):
    ∃i:V5,¬marked m G i ∧ (layout m G i).card<(colors (m+1) G).card:=by
  let T:=layout m G
  let U:=colors (m+1) G
  have K:∀j:V5,T j⊆U:=shrinks
  obtain ⟨j,J⟩:=B
  have R:3≤U.card:=(L j).trans (card_le_card (K j))
  obtain ⟨a,r,C⟩:=private_line J
  have G₀:=many K C
  obtain ⟨i,I⟩:=card_pos.mp (by omega:0<((Bleached T U).erase j).card)
  have D:=mem_bleached.mp (mem_erase.mp I).2
  have Y:4≤U.card:=by have M:3≤(T i).card:=L i;omega
  by_contra! W
  have A:∀k∈Bleached T U,marked m G k:=fun k H=>by
    by_contra M
    exact (mem_bleached.mp H).not_ge (W k M)
  obtain ⟨b,s,E⟩:=private_line (A _ (mem_erase.mp I).2)
  have Q:=many K E
  obtain ⟨h,H⟩:∃h:V5,¬marked m G h:=by
    by_contra! M
    obtain ⟨h,Z⟩:=small (S:=T) (fun l=>private_line (M l))
    have M':3≤(T h).card:=L h
    omega
  have H₀:h∉Bleached T U:=fun X=>H (A h X)
  have N:h≠i:=by rintro rfl;exact H₀ (mem_erase.mp I).2
  have X:4≤(T h).card:=Y.trans (W h H)
  have Z:=two_rows (S:=T) (W:=(Bleached T U).erase i) N
    (fun V=>H₀ (mem_erase.mp V).2) (notMem_erase i _)
    (fun k V=>private_line (A k (mem_erase.mp V).2))
  have J₁:3≤(T i).card:=L i
  have J₂:(5-(T h).card)*(5-(T i).card)≤1*2:=Nat.mul_le_mul (by omega) (by omega)
  omega

theorem pairBranch (L:∀i:V5,2≤(layout m G i).card) (B:∃i:V5,(layout m G i).card≤2):
    ∃i:V5,(layout m G i).card=2 ∧ ∀A,(rays (layout m G) i A).card≤2:=by
  obtain ⟨i,U⟩:=B
  by_cases D:∀A,(rays (layout m G) i A).card≤2
  · exact ⟨i,U.antisymm (L i),D⟩
  push Not at D
  obtain ⟨A,R⟩:=D
  have N:i+1≠i:=by simp
  have Z:=Private.limit N (layout m G) A
  exact ⟨i+1,by have:=L (i+1);omega,fun B=>(spare L
    (by omega:5≤(rays (layout m G) i A).card+2) N B).trans (by decide)⟩

end Torus.Pencil.Arbor.Depth.Tangent
