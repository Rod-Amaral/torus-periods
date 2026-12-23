import TorusFiveArborBranchRayGroupTrio
namespace Torus.Pencil.Arbor.Depth.BranchRay.Groups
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

theorem price_step (H:Lip 3 z) (P:PartialPrefix 3 (m+1) D z f A)
    (X:x<3^m) (C:f (put i x)=A) (b:ℕ):
    groupSize 3 (m+1) f A+3*need m b D (child z i) x≤
      groupSize 3 m (f ∘ put i) A+need (m+1) b D z (put i x):=by
  have :=late_charge H P (i:=i) X C b
  have :=spare_step H i m b D x
  unfold need
  omega

theorem Node.full_trio (G:Node 1 z f A B)
    (Q:7≤groupSize 3 2 f A) (U:groupSize 3 2 f A<9):
    PartialPrefix 3 2 6 z f A ∧ ∃x<3^2,f x=A ∧ groupSize 3 2 f A+6≤need 2 1 6 z x:=by
  obtain ⟨i,I,_⟩:=Canopy.fullest 1 f A
  norm_num at I
  have M:3≤groupSize 3 1 (f ∘ put i) A:=by omega
  have S:Solid 3 1 (f ∘ put i) A:=enough M
  have P:=G.mono_share U M
  obtain ⟨x,X,C,W⟩:=Reserve.start (k:=0) (b:=1) (D:=6) (G.good.restrict i) (G.mono U M) S
  have E:=price_step G.good.lip P (i:=i) X C 1
  rw [full_size S] at E
  refine ⟨P,put i x,put_lt i X,C,?_⟩
  norm_num [penalty] at E W
  omega

theorem Node.nine (G:Node 1 z f A B) (Q:5≤groupSize 3 2 f A) (U:groupSize 3 2 f A≤6)
    (M:groupSize 3 2 f A=5→Margin 1 2 z f A):
    PartialPrefix 3 2 6 z f A ∧ ∃x<3^2,f x=A ∧ groupSize 3 2 f A+1≤Duet.late 2 1 6 z x:=by
  obtain ⟨i,I,_⟩:=Canopy.fullest 1 f A
  norm_num at I
  by_cases D₁:∀l:F,groupSize 3 1 (f ∘ put l) A<3^1
  · have V (l:F):=(G.down D₁ l).one
    have P:PartialPrefix 3 2 6 z f A:=by
      by_cases W:groupSize 3 2 f A=5
      · exact (M W).dominate G.good.lip G.tint (by decide) (V i).share (by omega) (by decide)
      apply G.merge (by decide) _ (fun l=>(V l).share)
      intro l
      rw [row_sum (i:=l) 1 f A (by decide:(0:F)≠1)] at Q W
      have :=D₁ (l+1)
      have :=D₁ (l-1)
      norm_num at *
      omega
    have Z:Gain 2 6 z f A:=⟨P,V⟩
    obtain ⟨x,X,C,K⟩:=Canopy.pressure G.good.lip Z (by omega) 1
    refine ⟨P,x,X,C,le_trans ?_ K⟩
    rcases (show groupSize 3 2 f A=5 ∨ groupSize 3 2 f A=6 by omega) with E|E <;> rw [E] <;> decide
  push Not at D₁
  obtain ⟨l,L⟩:=D₁
  have S:Solid 3 1 (f ∘ put l) A:=enough L
  have P:=G.mono_share (by omega) L
  have X:0<3^1:=by decide
  have E:=late_charge G.good.lip P (i:=l) X (S _ X) 1
  have W:=deep_full (Lip.sub G.good.lip l) (G.mono (by omega) L) S X 1
  rw [full_size S] at E
  refine ⟨P,put l 0,put_lt l X,S _ X,?_⟩
  norm_num at E W
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Groups
