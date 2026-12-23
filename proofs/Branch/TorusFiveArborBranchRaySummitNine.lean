import TorusFiveArborBranchRayPeakCases
namespace Torus.Pencil.Arbor.Depth.BranchRay.Summit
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
open Torus.Pencil.Arbor.Depth.BranchRay.Mesh
open Torus.Pencil.Arbor.Depth.BranchRay.Rim
open Torus.Pencil.Arbor.Depth.BranchRay.Peak


theorem pair_fee (H:Lip 3 z) (P:PartialPrefix 3 1 D z f A) (Q:groupSize 3 1 f A=2) (b:ℕ):
    ∃w<3^1,f w=A ∧ 1≤need 1 b D z w:=by
  have K₀:0<groupSize 3 1 f A:=by omega
  obtain ⟨w,W⟩:=card_pos.mp K₀
  obtain ⟨Y,C⟩:=mem_filter.mp W
  obtain ⟨o,u,U,rfl⟩:=breakdown (mem_range.mp Y)
  have E:=price_step H P (i:=o) U C b
  have K:groupSize 3 0 (f ∘ put o) A≤1:=
    le_trans (card_filter_le _ _) (card_range _).le
  norm_num only [Nat.reduceAdd] at E
  exact ⟨_,mem_range.mp Y,C,by omega⟩

theorem nine (H:Feasible 3 2 (2+(b+(t+2)+1)) z) (P:Prefix 3 2 (t+1) z):
    ∃y<3^2,5≤need 2 b (t+2) z y:=by
  obtain ⟨g,T⟩:=P.tint
  by_cases K:∃i u:F,3≤matrix g 1 i u
  · obtain ⟨i,u,U⟩:=K
    have S:Solid 3 1 (g ∘ put i) u:=Groups.enough U
    by_cases J:Solid 3 2 g u
    · have D:=price_step H.lip (show PartialPrefix 3 2 (t+2) z g u from agree_digit T u) (i:=i) (by decide:0<3^1) (S _ (by decide)) b
      rw [full_size S,full_size J] at D
      refine ⟨_,put_lt i (by decide:0<3^1),?_⟩
      norm_num only [Nat.reduceAdd,Nat.reducePow] at D
      omega
    obtain ⟨l,L,w,W,C⟩:=beyond_three J S
    obtain ⟨r,R,V⟩:=(T.open_at H L W C).fill S
    have Z:Feasible 3 (0+1) (0+1+(b+(t+2)+1)) (child z i):=by
      have HH:Feasible 3 (1+1) (0+1+(b+(t+2)+1)+1) z:=by
        rwa [show 0+1+(b+(t+2)+1)+1=2+(b+(t+2)+1) by omega]
      exact HH.restrict i
    have Q:Prefix 3 1 (t+1) (child z i):=
      fun x X y Y=>((T.down H.lip i).diff X Y).mp ((S _ X).trans (S _ Y).symm)
    have E:=prefixSilent Z Q R (fun x X=>by have:=V x X;norm_num at this;exact this)
    have D:Gain 1 (t+2) (child z i) (g ∘ put i) u:=
      ⟨fun y X _ v V₁ _=>E.decide_more (by decide) Z 0 y X v V₁ (by simp),fun _=>trivial⟩
    obtain ⟨y,Y,_,F₁⟩:=Reserve.start (k:=0) (b:=b) Z D S
    have K:=price_step H.lip (show PartialPrefix 3 2 (t+2) z g u from agree_digit T u) (i:=i) Y (S _ Y) b
    rw [full_size S] at K
    norm_num [penalty] at F₁
    refine ⟨_,put_lt i Y,?_⟩
    norm_num only [Nat.reduceAdd,Nat.reducePow] at K;omega
  push Not at K
  obtain ⟨Q,_,V⟩:=Peak.table H T (fun i u L=>((K i u).not_ge L).elim)
  obtain ⟨u,M⟩:=Peak.top Q
  have L:4≤groupSize 3 2 g u:=by rcases M with M|⟨M,_⟩ <;> omega
  obtain ⟨i,E,F₁⟩:=V _ L
  obtain ⟨y,Y,C,A₁⟩:=pair_fee (H.restrict i).lip (pair_rise H T F₁) E b
  have D:=price_step H.lip (show PartialPrefix 3 2 (t+2) z g u from agree_digit T u) (i:=i) Y C b
  unfold matrix at E
  refine ⟨_,put_lt i Y,?_⟩
  norm_num only [Nat.reduceAdd] at D
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Summit
