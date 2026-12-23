import TorusFiveArborScreenTight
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

theorem Tight.four (G:Tight z g A):
    ∀i:F,matrix g 2 i A=4 ∧ Peak.Both (matrix g 2) i A:=by
  rcases Zebra.rich G.basin A ((matrix_sum _ 2 _).symm.trans G.large) with W|⟨j,J,H⟩
  · exact W
  exfalso
  apply G.varies
  have K:=Zebra.warm G.basin (show 4≤matrix g 2 j A by omega) H
  unfold matrix at J
  apply Peak.gather G.basin.good.lip (agree_digit G.basin.color A) K (by omega)
  intro r R x X C
  have :=G.light r R x X C
  norm_num only [Nat.reduceAdd]
  omega

theorem Tight.deep (G:Tight z g A) (i:F):PartialPrefix 3 2 5 (child z i) (g ∘ put i) A:=
  G.rise (G.four i).1.ge (G.four i).2 (warm4 G.basin (G.four i).2 (fun j=>(G.four j).1))

theorem Tight.witness (G:Tight z g A):
    ∃i l:F,∃x y:ℕ,x<3^2 ∧ y<3^2 ∧ g (put i x)=A ∧ g (put l y)=A ∧ i≠l ∧
      ¬(3:ℤ)^5∣z (put l y)-z (put i x):=by
  have W:=G.varies
  unfold PartialPrefix at W
  push Not at W
  obtain ⟨x,X,C,y,Y,V,K⟩:=W
  obtain ⟨i,u,U,rfl⟩:=breakdown X
  obtain ⟨l,v,L,rfl⟩:=breakdown Y
  refine ⟨i,l,u,v,U,L,C,V,?_,K⟩
  rintro rfl
  apply K
  rw [dy G.basin.good.lip]
  exact dvd_mul_of_dvd_right (G.deep _ _ U C _ L V) _


theorem Tight.move (G:Tight z g A):
    ∃l r:F,∃x<3^3,g x=A ∧ (x:F)≠l ∧ r≠0 ∧
      ∀y<3^2,g (put l y)=A →
        Exact 3 0 ((put l y:ℤ)-x) ∧ matchAt 3 4 0 r ((put l y:ℤ)-x) (z (put l y)-z x):=by
  obtain ⟨i,l,x,y,X,Y,C,D,N,K⟩:=G.witness
  have E:Exact 3 0 ((put l y:ℤ)-put i x):=by
    refine ⟨by simp,?_⟩
    rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,Int.cast_natCast,
      put_cast,put_cast]
    exact N
  have P:=(G.basin.color.diff (put_lt i X) (put_lt l Y)).mp (C.trans D.symm)
  obtain ⟨r,R,M⟩:=Pure.sign E (d:=4) P K
  refine ⟨l,r,_,put_lt i X,C,by rw [put_cast];exact N,R,?_⟩
  intro v V U
  have D₁:(3:ℤ)^5∣z (put l v)-z (put l y):=by
    rw [dy G.basin.good.lip]
    exact dvd_mul_of_dvd_right (G.deep _ _ Y D _ V U) _
  have E₁:Exact 3 0 ((put l v:ℤ)-put i x):=by
    refine ⟨by simp,?_⟩
    rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,Int.cast_natCast,
      put_cast,put_cast]
    exact N
  have J:matchAt 3 4 0 r ((put l v:ℤ)-put l y) (z (put l v)-z (put l y)):=by
    rw [matchAt,Int.modEq_iff_dvd,dx]
    apply dvd_sub _ D₁
    exact ⟨r.val*((v:ℤ)-y),by norm_num;ring⟩
  refine ⟨E₁,?_⟩
  unfold matchAt at *
  simpa only [←mul_add,sub_add_sub_cancel] using Int.ModEq.add J M

end Torus.Pencil.Arbor.Depth.Screen
