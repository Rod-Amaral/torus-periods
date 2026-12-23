import TorusFiveArborBranchRayCeiling
namespace Torus.Pencil.Arbor.Depth.BranchRay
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

theorem Grid.small_lean (G:Grid 1 n z f A B)
    (Q:4≤groupSize 3 2 f A):Leaning 0 A 1 f:=by
  refine ⟨fun i=>G.mixed.down i,?_⟩
  have E:∃i:F,2≤groupSize 3 1 (f ∘ put i) A:=by
    by_contra! R
    rw [sizes,sum3] at Q
    have :=R 0
    have :=R 1
    have :=R 2
    omega
  obtain ⟨i,I⟩:=E
  exact ⟨i,by norm_num;omega⟩

theorem Grid.peak9 (_G:Grid 2 n z f A B)
    (Q:14≤groupSize 3 3 f A):
    ∃i:F,5≤groupSize 3 2 (f ∘ put i) A ∧
      (16≤groupSize 3 3 f A→6≤groupSize 3 2 (f ∘ put i) A):=by
  obtain ⟨i,I,_⟩:=Canopy.fullest 2 f A
  norm_num at I
  exact ⟨i,by omega,by omega⟩

theorem Grid.strong27 (G:Grid 2 (n+1) z f A B) (Q:14≤groupSize 3 3 f A)
    (E:∀i:F,4≤groupSize 3 2 (f ∘ put i) A):
    PartialPrefix 3 3 6 z f A:=by
  obtain ⟨i,I,_⟩:=G.peak9 Q
  have L:Leaning 0 A 2 f:=⟨fun l=>(G.down l).small_lean (E l),i,by norm_num;omega⟩
  have V:3^2<groupSize 3 3 f A:=by norm_num;omega
  exact (L.cover.gain (G.shelter V) G.good G.tint G.binary G.ne (by decide)).share

theorem Grid.thin27 (G:Grid 2 (n+1) z f A B) (Q:14≤groupSize 3 3 f A)
    (E:groupSize 3 2 (f ∘ put i) A<4):
    groupSize 3 3 f A<18 ∧ ∃l:F,6≤groupSize 3 2 (f ∘ put l) A:=by
  rw [row_sum (i:=i) 2 f A (by decide:(0:F)≠1)] at Q ⊢
  have H (l:F):groupSize 3 2 (f ∘ put l) A≤6:=(G.mixed.down l).count.2
  have :=H (i+1)
  have :=H (i-1)
  refine ⟨by omega,?_⟩
  by_cases K:6≤groupSize 3 2 (f ∘ put (i+1)) A
  · exact ⟨i+1,K⟩
  exact ⟨i-1,by omega⟩

theorem Grid.branch_share (G:Grid 5 14 z f A B) (K:Ceiling f A q)
    (Q:14≤q) (E:count27 f A i l h=q):
    PartialPrefix 3 3 6 (child (localz z i l) h) (localf f i l ∘ put h) A:=by
  have H:=(G.cell i l).down h
  have L:14≤groupSize 3 3 (localf f i l ∘ put h) A:=Q.trans_eq E.symm
  by_cases V:∀e:F,4≤groupSize 3 2 ((localf f i l ∘ put h) ∘ put e) A
  · exact H.strong27 L V
  push Not at V
  obtain ⟨j,J⟩:=V
  obtain ⟨N,e,W⟩:=H.thin27 L J
  have M:=G.branch_margin K (E.symm.trans_lt N) i l h
  exact M.dominate H.good.lip H.tint (by decide) ((H.down e).nine (by omega)).share W (by decide)
end Torus.Pencil.Arbor.Depth.BranchRay
