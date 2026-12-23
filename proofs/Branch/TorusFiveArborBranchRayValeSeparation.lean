import TorusFiveArborBranchRayPrismConclusion
namespace Torus.Pencil.Arbor.Depth.BranchRay.Vale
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
open Torus.Pencil.Arbor.Depth.BranchRay.Summit
open Torus.Pencil.Arbor.Depth.BranchRay.Route
open Torus.Pencil.Arbor.Depth.BranchRay.Zebra
variable {C:F}
variable {α₀ β₀ χ₀ : ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Prism


set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4000

theorem separate (H:Feasible 3 (m+1) n z) (T:Tint 3 (m+1) d z f)
    (S:Solid 3 m (f ∘ put i) A) (X:x<3^m) (Y:y<3^m)
    (D:f (put l x)≠A) (E:f (put h y)≠A)
    (K:f (put l x)≠f (put h y)):l=h:=by
  by_contra N
  have I:l≠i:=by rintro rfl;exact D (S _ X)
  have J:h≠i:=by rintro rfl;exact E (S _ Y)
  let B:=f (put l x)
  let C:=f (put h y)
  have U:0<matrix f m l B:=card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_range.mpr X,show f (put l x)=B from rfl⟩⟩
  have V:0<matrix f m h C:=card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_range.mpr Y,show f (put h y)=C from rfl⟩⟩
  have W:matrix f m i A=3^m:=full_size S
  obtain ⟨r,R,P⟩:=(show ∀A B C:F,B≠A→C≠A→B≠C→∃r:F,r≠0 ∧ B+r=A ∧ B-r=C
    by decide) A B C D E K
  rcases (show ∀i l h:F,l≠i→h≠i→l≠h→(l+1=i ∧ l-1=h) ∨ (l+1=h ∧ l-1=i) by decide) i l h I J N
    with ⟨L,M⟩|⟨L,M⟩
  · have Z:=Matrix.rays_bound H T U R
    rw [Matrix.rays,L,M,P.1,P.2,W] at Z
    omega
  have Z:=Matrix.rays_bound H T U (neg_ne_zero.mpr R)
  rw [Matrix.rays,L,M,←sub_eq_add_neg,sub_neg_eq_add,P.1,P.2,W] at Z
  omega

def Many (m:ℕ) (f:ℕ→F):Prop:=∀u:F,∃x<3^m,f x=u

theorem many_or_binary (m:ℕ) (f:ℕ→F) (A:F):
    Many m f ∨ (∃B:F,A≠B ∧ Binary m f A B) ∨ (∀x<3^m,f x≠A):=by
  by_cases K:Many m f
  · exact .inl K
  unfold Many at K
  push Not at K
  obtain ⟨u,U⟩:=K
  by_cases V:u=A
  · subst u;exact .inr (.inr U)
  obtain ⟨B,E,D⟩:=Torus.Pencil.Trio.other V
  exact .inr (.inl ⟨B,E.symm,fun x X=>
    (show ∀A B u v:F,u≠A→B≠A→B≠u→v≠u→v=A ∨ v=B by decide) _ _ _ _ V E D (U _ X)⟩)

structure Island (m:ℕ) (f:ℕ→F) (A l:F):Prop where
  outer:∀h:F,h≠l → Solid 3 m (f ∘ put h) A
  inner:∀B:F,B≠A → ∃x<3^m,f (put l x)=B

theorem cluster (H:Feasible 3 (m+1) n z) (T:Tint 3 (m+1) d z f)
    (S:Solid 3 m (f ∘ put i) A) (V:Many (m+1) f):∃l:F,i≠l ∧ Island m f A l:=by
  obtain ⟨x,X,B⟩:=V (A+1)
  obtain ⟨y,Y,C⟩:=V (A-1)
  obtain ⟨l,u,U,rfl⟩:=breakdown X
  obtain ⟨h,v,W,rfl⟩:=breakdown Y
  have D:f (put l u)≠A:=by rw [B];simp
  have E:f (put h v)≠A:=by rw [C];simp
  have N:f (put l u)≠f (put h v):=by rw [B,C];exact (show ∀A:F,A+1≠A-1 by decide) _
  obtain rfl:=separate H T S U W D E N
  refine ⟨l,by rintro rfl;exact D (S _ U),?_,?_⟩
  · intro j J t Z
    by_contra Q
    change f (put j t)≠A at Q
    by_cases K:f (put j t)=f (put l u)
    · exact J (separate H T S Z W Q E (by rw [K];exact N))
    exact J (separate H T S Z U Q D K)
  intro b P
  rcases (show ∀A B:F,B≠A→B=A+1 ∨ B=A-1 by decide) A b P with rfl|rfl
  · exact ⟨u,U,B⟩
  exact ⟨v,W,C⟩

end Torus.Pencil.Arbor.Depth.BranchRay.Vale
