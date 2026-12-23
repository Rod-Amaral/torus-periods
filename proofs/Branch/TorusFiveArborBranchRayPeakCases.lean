import TorusFiveArborBranchRayPeakFlat
namespace Torus.Pencil.Arbor.Depth.BranchRay.Peak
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


structure Enclosed (z:ℕ→ℤ) (f:ℕ→F) (A B i:F):Prop where
  node:Node 4 z f A B
  all:Solid 3 4 (f ∘ put i) A
  outer:∃l:F,l≠i ∧ ∃y<3^4,f (put l y)=B
  budget:Flow.Budget 3 4 2 5 5 z

theorem Enclosed.split (G:Enclosed z f A B i):
    (∃l:F,l≠i ∧ Solid 3 4 (f ∘ put l) A) ∨ Solo z f A B i:=by
  by_cases K:∃l:F,l≠i ∧ Solid 3 4 (f ∘ put l) A
  · exact Or.inl K
  refine Or.inr ⟨G.node,G.all,?_,G.budget⟩
  intro l L
  by_contra! T
  exact K ⟨l,L,fun y Y=>(G.node.binary _ (put_lt l Y)).resolve_right (T y Y)⟩

theorem four (_G:Node 5 z f A B) (Q:¬ConstantClass 6 1 f) (i:F):
    groupSize 3 5 (f ∘ put i) A<3^5:=by
  by_contra! L
  have P:=Groups.enough L
  have X:0<3^5:=by decide
  exact Q (ConstantClass.up (i:=i) ⟨0,X,fun y Y _=>(P _ Y).trans (P _ X).symm⟩)

theorem enclose (G:Node 5 z f A B) (Q:¬ConstantClass 6 1 f)
    (X:x<3^6) (P:∀(y:ℕ),y<3^6 → (3:ℤ)^2∣(y:ℤ)-x → f y=A):
    ∃i l:F,Enclosed (child z i) (f ∘ put i) A B l:=by
  obtain ⟨i,u,U,rfl⟩:=breakdown X
  obtain ⟨l,v,V,rfl⟩:=breakdown U
  have M:=G.down (four G Q) i
  have W:Flow.Budget 3 5 1 6 5 z:=Flow.root_budget G.good (b:=1) (D:=6) rfl
  have S:Solid 3 4 ((f ∘ put i) ∘ put l) A:=by
    intro y Y
    apply P _ (put_lt i (put_lt l Y))
    rw [dx,dx,pow_succ',pow_one]
    exact mul_dvd_mul_left _ (dvd_mul_right _ _)
  have D:0<groupSize 3 5 (f ∘ put i) B:=by
    have :=(G.binary.down i).total G.ne
    have :=four G Q i
    omega
  obtain ⟨y,Y⟩:=card_pos.mp D
  obtain ⟨Y,C⟩:=mem_filter.mp Y
  obtain ⟨h,t,T,rfl⟩:=breakdown (mem_range.mp Y)
  have L:h≠l:=by intro J;subst h;exact G.ne ((S _ T).symm.trans C)
  exact ⟨i,l,M,S,⟨h,L,t,T,C⟩,W.down G.good (prefix_tint G.tint) i⟩

theorem cases729 (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (V:Binary 6 f A B) (N:A≠B) (Q:¬ConstantClass 6 1 f):
    ∃i l:F,Enclosed (child z i) (f ∘ put i) A B l ∨ Enclosed (child z i) (f ∘ put i) B A l:=by
  obtain ⟨x,X,P⟩:=eightyone729 H T V N
  rcases V _ X with E|E
  · obtain ⟨i,l,W⟩:=enclose (node H T V N) Q X (fun y Y K=>(P _ Y K).trans E)
    exact ⟨i,l,Or.inl W⟩
  obtain ⟨i,l,W⟩:=enclose (node H T V.swap N.symm) Q X (fun y Y K=>(P _ Y K).trans E)
  exact ⟨i,l,Or.inr W⟩

theorem Solo.trichotomy (G:Solo z f A B i):
    Prefix 3 4 5 (child z i) ∨
    (Shelf (child z i) (sky z i) ∧ ∀h:F,
      let g:=sky z i ∘ put h
      let M:=matrix g 2
      100*High M+Low M∈narrow ∧ ∀j k u:F,matrix (g ∘ put j) 1 k u≤2):=by
  by_cases K:∀u:F,¬Solid 3 4 (sky z i) u
  · have S:=G.shelf K
    exact Or.inr ⟨S,fun h=>⟨S.narrow h,fun j=>((S.basin h).table (S.mixed h) j).2.1⟩⟩
  push Not at K
  obtain ⟨u,U⟩:=K
  exact Or.inl fun x X y Y=>(G.color.diff X Y).mp ((U _ X).trans (U _ Y).symm)

end Torus.Pencil.Arbor.Depth.BranchRay.Peak
