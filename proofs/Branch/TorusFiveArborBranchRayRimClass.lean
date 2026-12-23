import TorusFiveArborBranchRayRimDue
namespace Torus.Pencil.Arbor.Depth.BranchRay.Rim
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

theorem available81 (_G:Node (m+4) z f A B)
    (Q:¬ConstantClass (m+5) (m+1) f) (i:F):
    groupSize 3 (m+4) (f ∘ put i) A<3^(m+4):=by
  by_contra! L
  have P:=Groups.enough L
  have X:0<3^(m+4):=by positivity
  exact Q (ConstantClass.up (i:=i) ⟨0,X,fun y Y _=>(P _ Y).trans (P _ X).symm⟩)

theorem available81_B (G:Node 4 z f A B) (Q:¬ConstantClass 5 1 f) (l:F):
    ∃y<3^4,f (put l y)=B:=by
  by_contra! K
  have V:Solid 3 4 (f ∘ put l) A:=fun y Y=>
    (G.binary _ (put_lt l Y)).resolve_right (K _ Y)
  exact (available81 (m:=0) G Q l).ne (full_size V)

theorem outside81 (G:Node 4 z f A B) (Q:¬ConstantClass 5 1 f) (i:F):
    Outside (child z i) (f ∘ put i) A:=by
  intro r R x X C
  have V:Visible 3 4 f i A:=Visible.of_common G.ne (fun l _=>available81_B G Q l)
  obtain ⟨l,L,y,Y,E⟩:=V r R
  obtain ⟨K,P⟩:=aim G.tint (I:=i) (L:=l) X Y C rfl E L
  obtain ⟨q,_,U,F₁⟩:=Sector.extend K P (by decide:0<5)
  exact ⟨q,U,anchor_limit G.good (put_lt l Y) K (by rw [U];exact R) F₁⟩

theorem descend (G:Node 5 z f A B) (Q:¬ConstantClass 6 2 f)
    (X:x<3^6) (P:∀(y:ℕ),y<3^6 → (3:ℤ)^3∣(y:ℤ)-x → f y=A):False:=by
  obtain ⟨i,u,U,rfl⟩:=breakdown X
  obtain ⟨l,v,V,rfl⟩:=breakdown U
  obtain ⟨h,w,W,rfl⟩:=breakdown V
  have M:=G.down (available81 (m:=1) G Q) i
  have L:¬ConstantClass 5 1 (f ∘ put i):=fun T=>Q (T.up (i:=i))
  have H:=M.down (available81 (m:=0) M L) l
  have F₁:=Flow.level729 G.good (prefix_tint G.tint) i l
  have S:Solid 3 3 (((f ∘ put i) ∘ put l) ∘ put h) A:=by
    intro y Y
    apply P _ (put_lt i (put_lt l (put_lt h Y)))
    rw [dx,dx,dx,pow_succ',pow_succ',pow_one]
    exact mul_dvd_mul_left _ (mul_dvd_mul_left _ (dvd_mul_right _ _))
  obtain ⟨y,Y,C⟩:=available81_B M L l
  obtain ⟨o,t,T,rfl⟩:=breakdown Y
  have N:o≠h:=by
    intro J
    subst o
    exact G.ne ((S _ T).symm.trans C)
  exact collapse (i:=h) (l:=o) (x:=t) ⟨H,S,N,T,C,F₁⟩ (outside81 M L l)

theorem eightyone729 (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (V:Binary 6 f A B) (N:A≠B):ConstantClass 6 2 f:=by
  by_contra Q
  obtain ⟨x,X,P⟩:=twentyseven729 H T V N
  rcases V _ X with E|E
  · exact descend (node H T V N) Q X (fun y Y W=>(P _ Y W).trans E)
  exact descend (node H T V.swap N.symm) Q X (fun y Y W=>(P _ Y W).trans E)

theorem frozen_eightyone (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (V:Binary 6 f A B) (N:A≠B):
    ∃x:ℕ,x<729 ∧ ∀y:ℕ,y<729→(3:ℤ)^2∣(y:ℤ)-x→(3:ℤ)^6∣z y-z x:=by
  obtain ⟨x,X,W⟩:=eightyone729 H T V N
  exact ⟨x,X,fun y Y K=>(T.diff X Y).mp (W y Y K).symm⟩
end Torus.Pencil.Arbor.Depth.BranchRay.Rim
