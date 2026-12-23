import TorusFiveArborTangentTight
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

theorem select (P:5≤p) (D:∀j:F,2≤(S j).card) (E:∀j:F,∃A r:F,Private S j A r):
    ∃i:F,2*(S i).card<p+1 ∧ ∀A:F,(rays S i A).card+3≤p:=by
  obtain ⟨i,U⟩:=small E
  by_cases L:∀A:F,(rays S i A).card+3≤p
  · exact ⟨i,U,L⟩
  push Not at L
  obtain ⟨A,R⟩:=L
  let l:=i+1
  have N:l≠i:=by simp [l]
  have C:=Private.limit N S A
  exact ⟨l,by omega,fun B=>by have:=spare D (by omega:p≤(rays S i A).card+2) N B;omega⟩

local instance : Fact (Nat.Prime 5):=⟨by decide⟩

theorem five {T:ZMod 5→Finset (ZMod 5)} (D:∀j,2≤(T j).card)
    (E:∀j,∃A r,Private T j A r):
    ∃i,(T i).card=2 ∧ ∀A,(rays T i A).card≤2:=by
  obtain ⟨i,U,V⟩:=select (by decide) D E
  exact ⟨i,by have:=D i;omega,fun A=>by have:=V A;omega⟩

end Torus.Pencil.Arbor.Depth.Tangent
