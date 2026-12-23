import TorusFiveArborBranchRayGalePanel
namespace Torus.Pencil.Arbor.Depth.BranchRay.Gale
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
open Torus.Pencil.Arbor.Depth.Quorum
open Torus.Pencil.Arbor.Depth.Chord
variable {l' C U₀ V₀:F} {N J₀ M M₀ b' x' y':ℕ}
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 5000
variable {V:Finset ℕ}
variable {L:F→Quorum.Poll} {D₀:Quorum.Poll}
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
open Torus.Pencil.Arbor.Depth.BranchRay.Zebra
variable {M₁:F→F→ℕ}
open Torus.Chain.Canopy.Last
open Torus.Pencil.Arbor.Depth.BranchRay.Fern
open Torus.Pencil.Arbor.Depth.BranchRay.Thicket
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.Jetty
variable {κ:F→F}
open Torus.Pencil.Arbor.Depth.BranchRay.Frost
open Torus.Pencil.Arbor.Depth.BranchRay.Floe
open Torus.Pencil.Arbor.Depth.BranchRay.Ice
open Torus.Pencil.Arbor.Depth.BranchRay.Rime
variable {u₀ v₀:ℤ} {I J O α β γ:F}
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Porch
variable {h₀ h₁:F}
open Torus.Pencil.Arbor.Depth.BranchRay.Frostline
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {σ:ℕ→ℕ} {Z:ℕ→ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Firth
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ m₁ m₂ m₃:ℕ}
open Torus.Pencil.Arbor.Depth.BranchRay.Fen
open Torus.Pencil.Arbor.Depth.Shoal
open Torus.Pencil.Arbor.Depth.BranchRay.Ferry
open Torus.Pencil.Arbor.Depth.BranchRay.Forest
open Torus.Pencil.Arbor.Depth.BranchRay.Forge
open Torus.Pencil.Arbor.Depth.BranchRay.Foray
open Torus.Pencil.Arbor.Depth.BranchRay.Glen
open Torus.Pencil.Arbor.Depth.BranchRay.Moment
open Torus.Pencil.Arbor.Depth.BranchRay.Glass
open Torus.Pencil.Arbor.Depth.Confluence
open Torus.Pencil.Arbor.Depth.BranchRay.Gate
open Torus.Pencil.Arbor.Depth.BranchRay.Gulf
open Torus.Pencil.Arbor.Depth.BranchRay.Glade
open Torus.Pencil.Arbor.Depth.BranchRay.Grotto
variable {δ:ℕ}

theorem Panel.nine (G:Panel δ 1 n z f A B) (J:1<δ) (Q:4≤groupSize 3 2 f A):
    Gain 2 δ z f A:=by
  have C:Cover 0 A 1 f:=by
    exact ⟨fun i=>G.mixed.down i,Q,fun L=>(Nat.lt_irrefl 0 L).elim⟩
  exact C.gain (G.shelter Q) G.good G.tint G.binary G.ne J

theorem Panel.small_lean (G:Panel δ 1 n z f A B)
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

theorem Panel.peak9 (_G:Panel δ 2 n z f A B)
    (Q:14≤groupSize 3 3 f A):
    ∃i:F,5≤groupSize 3 2 (f ∘ put i) A ∧
      (16≤groupSize 3 3 f A→6≤groupSize 3 2 (f ∘ put i) A):=by
  obtain ⟨i,I,_⟩:=Canopy.fullest 2 f A
  norm_num at I
  exact ⟨i,by omega,by omega⟩

theorem Panel.strong27 (G:Panel δ 2 (n+1) z f A B) (Q:14≤groupSize 3 3 f A)
    (J:2<δ) (E:∀i:F,4≤groupSize 3 2 (f ∘ put i) A):
    PartialPrefix 3 3 δ z f A:=by
  obtain ⟨i,I,_⟩:=G.peak9 Q
  have L:Leaning 0 A 2 f:=⟨fun l=>(G.down l).small_lean (E l),i,by norm_num;omega⟩
  have V:3^2<groupSize 3 3 f A:=by norm_num;omega
  exact (L.cover.gain (G.shelter V) G.good G.tint G.binary G.ne J).share

theorem Panel.thin27 (G:Panel δ 2 (n+1) z f A B) (Q:14≤groupSize 3 3 f A)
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

theorem Panel.complete_star (G:Panel δ 3 n z f A B)
    (Q:∀l:F,14≤groupSize 3 3 (f ∘ put l) A) (l i:F):
    Links 2 f A i l ∨ Links 2 f A l i:=by
  have E (o:F):=choices9 (weight 2 f A o) (by
    have :=Q o
    rw [sizes,sum3] at this
    exact this) (fun e=>((G.mixed.down o).down e).count.2)
  rcases (E l).2.2 with ⟨o,e,N,U,V⟩|⟨h,H⟩
  · obtain ⟨h,H⟩:=(E i).1
    left
    exact ⟨h,o,e,N,by omega,by omega,by omega,by norm_num;omega,by norm_num;omega⟩
  obtain ⟨o,e,N,U,V⟩:=(E i).2.1
  right
  exact ⟨h,o,e,N,by omega,by omega,by omega,by norm_num;omega,by norm_num;omega⟩

theorem Panel.shares (G:Panel δ 2 (n+1) z f A B)
    (Q:14≤groupSize 3 3 f A) (J:2<δ)
    (K:groupSize 3 3 f A<18 → Limit δ 2 6 z f A):
    PartialPrefix 3 3 δ z f A:=by
  by_cases V:∀e:F,4≤groupSize 3 2 (f ∘ put e) A
  · exact G.strong27 Q J V
  push Not at V
  obtain ⟨j,L⟩:=V
  obtain ⟨N,e,W⟩:=G.thin27 Q L
  exact (K N).dominate G.good.lip G.tint J ((G.down e).nine (by omega) (by omega)).share W (by decide)

end Torus.Pencil.Arbor.Depth.BranchRay.Gale
