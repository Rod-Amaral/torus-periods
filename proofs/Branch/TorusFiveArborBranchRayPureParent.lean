import TorusFiveArborBranchRayPureReject
namespace Torus.Pencil.Arbor.Depth.BranchRay.Pure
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

theorem available (_G:Node (m+3) z f A B)
    (Q:¬ConstantClass (m+4) (m+1) f) (i:F):
    groupSize 3 (m+3) (f ∘ put i) A<3^(m+3):=by
  by_contra! L
  have P:=Groups.enough L
  have X:0<3^(m+3):=by positivity
  exact Q (ConstantClass.up (i:=i) ⟨0,X,fun y Y _=>(P _ Y).trans (P _ X).symm⟩)

theorem available_B (G:Node 3 z f A B) (Q:¬ConstantClass 4 1 f) (l:F):
    ∃y<3^3,f (put l y)=B:=by
  by_contra! K
  have V:Solid 3 3 (f ∘ put l) A:=fun y Y=>
    (G.binary _ (put_lt l Y)).resolve_right (K _ Y)
  exact (available (m:=0) G Q l).ne (full_size V)

theorem outside (G:Node 3 z f A B) (Q:¬ConstantClass 4 1 f) (i:F):
    Out (child z i) (f ∘ put i) A:=by
  intro r R x X C
  have V:Visible 3 3 f i A:=Visible.of_common G.ne (fun l _=>available_B G Q l)
  obtain ⟨l,L,y,Y,E⟩:=V r R
  obtain ⟨K,P⟩:=aim G.tint (I:=i) (L:=l) X Y C rfl E L
  obtain ⟨q,_,U,F₁⟩:=Sector.extend K P (by decide:0<4)
  exact ⟨q,U,anchor_limit G.good (put_lt l Y) K (by rw [U];exact R) F₁⟩

theorem collapse (G:Node 2 z f A B) (Q:¬ConstantClass 3 0 f) (O:Out z f A)
    (X:x<3^3) (P:∀(y:ℕ),y<3^3→(3:ℤ)^1∣(y:ℤ)-x→f y=A):False:=by
  obtain ⟨i,u,U,rfl⟩:=breakdown X
  have S:Solid 3 2 (f ∘ put i) A:=by
    intro w W
    apply P _ (put_lt i W)
    rw [dx,pow_one]
    exact dvd_mul_right _ _
  have K:∃l:F,l≠i ∧ ∃v<3^2,f (put l v)=B:=by
    by_contra! L
    have H:Solid 3 3 f A:=by
      intro y Y
      obtain ⟨l,v,V,rfl⟩:=breakdown Y
      by_cases W:l=i
      · subst l;exact S _ V
      exact (G.binary _ Y).resolve_right (L _ W _ V)
    exact Q ⟨0,by decide,fun y Y _=>(H _ Y).trans (H _ (by decide)).symm⟩
  obtain ⟨l,L,v,V,W⟩:=K
  exact reject G S L V W O
end Torus.Pencil.Arbor.Depth.BranchRay.Pure
