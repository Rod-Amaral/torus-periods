import TorusFiveArborBranchRayMeshThird
namespace Torus.Pencil.Arbor.Depth.BranchRay.Mesh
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

theorem quiet_triple (H:Feasible 3 2 (n+1) z) (T:Tint 3 2 1 z f)
    (Q:groupSize 3 2 f A=6) (S:Solid 3 1 (f ∘ put i) A):
    Prefix 3 1 2 (child z i):=by
  have P:Beyond 3 1 f i A:=by
    by_contra K
    unfold Beyond at K
    push Not at K
    have V:Solid 3 2 f A:=by
      intro y Y
      obtain ⟨l,u,U,rfl⟩:=breakdown Y
      by_cases W:l=i
      · subst l;exact S _ U
      exact K l W u U
    rw [full_size V] at Q;contradiction
  obtain ⟨l,N,u,U,W⟩:=P
  have M:Room 3 0 1 (child z i):=(T.open_at H (i:=i) N U W).fill S
  have L:Prefix 3 1 1 (child z i):=fun _ X _ Y=>
    ((T.down H.lip i).diff X Y).mp ((S _ X).trans (S _ Y).symm)
  obtain ⟨g,D⟩:=L.tint
  have F₁:Solid 3 0 (g ∘ put (0:F)) (g (put (0:F) 0)):=by
    intro x X
    rw [show x=0 by norm_num at X;omega]
    rfl
  have K:=one_color (H.restrict i) D M F₁
  exact fun _ X _ Y=>(D.diff X Y).mp ((K _ X).trans (K _ Y).symm)

theorem quiet_two (H:Feasible 3 2 n z) (T:Tint 3 2 1 z f)
    (M:Binary 2 f A B) (N:A≠B)
    (Q:∀j:F,groupSize 3 1 (f ∘ put j) A≤2) (i:F):
    PartialPrefix 3 1 2 (child z i) (f ∘ put i) A:=by
  intro u U C v V E
  obtain ⟨a,y,Y,rfl⟩:=breakdown U
  obtain ⟨b,w,W,rfl⟩:=breakdown V
  have K:=Duet.reset (i:=i) (q:=2) M N H T (fun l _=>Q l)
  by_cases J:b=a
  · subst b
    rw [show y=w by norm_num at Y W;omega,sub_self]
    exact dvd_zero _
  by_contra L
  obtain ⟨r,R,D⟩:=Halves.slope K.agree J Y W C E L
  have I:=K.bound _ (put_lt a Y) C r R
  rw [load_step (Lip.sub H.lip i)] at I
  have F₁:1≤mass 3 0 1 (child z i) a y r b:=by
    unfold mass
    apply le_trans _ (single_le_sum (fun _ _=>Nat.zero_le _) (mem_range.mpr W))
    rw [ite_eq_left (And.intro J D)]
  have F₂:=single_le_sum (f:=mass 3 0 1 (child z i) a y r) (fun _ _=>Nat.zero_le _) (mem_univ b)
  exact (by decide:¬1≤2/3) (F₁.trans (F₂.trans ((Nat.le_add_right _ _).trans I)))

end Torus.Pencil.Arbor.Depth.BranchRay.Mesh
