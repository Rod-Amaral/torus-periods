import TorusFiveArborScreenSeven
namespace Torus.Pencil.Arbor.Depth.Screen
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
open Torus.Pencil.Arbor.Depth.BranchRay
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
open Torus.Pencil.Arbor.Depth.Sheaf
open Torus.Pencil.Arbor.Depth.Reciprocal
open Torus.Pencil.Arbor.Depth.Survey

theorem miss81 (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (S:Solid 3 5 (f ∘ put i) A) (I:i≠l) (N:B≠A):
    Reciprocal.coverage 3 2 (painted 5 l f B)<3:=by
  let r:=(B-A)/(l-i)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr N) (sub_ne_zero.mpr I.symm)
  have K:B-A=r*(l-i):=(div_mul_cancel₀ _ (sub_ne_zero.mpr I.symm)).symm
  obtain ⟨g,Y⟩:=next_tint H T S 0
  by_contra! C
  exact (panel H T S I K R C 0 Y).false

theorem absent81 (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (S:Solid 3 5 (f ∘ put i) A) (I:i≠l) (N:B≠A):
    ∃h:F,∀w<3^4,f (put l (put h w))≠B:=by
  have K:=miss81 H T S I N
  have Q:=Reciprocal.counts 5 1 l f B
  norm_num only [Nat.reducePow,Nat.reduceAdd] at Q
  obtain ⟨k,M⟩:=card_pos.mp (by omega:0<(emptyClasses 5 1 l f B).card)
  obtain ⟨_,V⟩:=mem_filter.mp M
  refine ⟨(k:F),fun w W=>V _ (put_lt _ W) ?_⟩
  change put (k:F) w%3=k%3
  rw [put,Nat.add_mul_mod_self_left,ZMod.val_natCast,Nat.mod_mod]

theorem propagate (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (S:Solid 3 5 (f ∘ put i) A) (N:A≠B) (V:Binary 6 f A B):Solid 3 6 f A:=by
  intro x X
  obtain ⟨l,w,W,rfl⟩:=breakdown X
  by_cases L:i=l
  · subst l;exact S _ W
  obtain ⟨h,Q⟩:=absent81 H T S L N.symm
  have D:Solid 3 4 ((f ∘ put l) ∘ put h) A:=fun _ Y=>
    (V _ (put_lt l (put_lt h Y))).resolve_right (Q _ Y)
  exact Prism.solid729 H T D _ W

theorem binary (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (V:Binary 6 f A B) (N:A≠B):Solid 3 6 f A ∨ Solid 3 6 f B:=by
  obtain ⟨i,u,U,_⟩:=Survey.binary729 H T V N
  have D:f (put i 0)=u:=U 0 (by decide)
  rcases V _ (put_lt (a:=5) i (by decide:0<3^5)) with W|W
  · rw [D] at W
    rw [W] at U
    exact .inl (propagate H T U N V)
  rw [D] at W
  rw [W] at U
  exact .inr (propagate H T U N.symm (fun _ X=>(V _ X).symm))

theorem frozen729 (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (V:Binary 6 f A B) (N:A≠B):Prefix 3 6 6 z:=by
  intro x X y Y
  apply (T.diff X Y).mp
  rcases binary H T V N with W|W <;>exact (W _ X).trans (W _ Y).symm

end Torus.Pencil.Arbor.Depth.Screen
