import TorusFiveArborStreamBias
namespace Torus.Pencil.Arbor.Depth.Stream
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Fuse Torus.Pencil.Fuse.Wing Torus.Pencil.Fuse.Arbor
variable {x y d a b t n j k s : ℕ} {z : ℕ→ℤ} {C:Policy 3}
local notation "F" => ZMod 3
variable {i l r h u o : ZMod 3}
open Torus.Pencil.Fuse.Envelope
variable {f:ℕ→ZMod 3} {v w m:ZMod 3}
open Torus.Pencil.Fuse.Arbor.BranchRay
variable {M:Map'} {q e A B p P Q X Y:ℕ}
variable {S:F→Fin 24}
open Torus.Pencil.Arbor.Depth.Globe
open Torus.Pencil.Arbor.Depth.BranchRay.Early
variable {m₀:ℕ}
variable {p₀:ℕ} [Fact p₀.Prime] {ρ σ:ZMod p₀} {I O:ℤ}
variable {g:ℕ→ZMod 3}
open Torus.Pencil.Arbor.Depth.Lens Torus.Pencil.Arbor.Depth.Canopy
open Torus.Pencil.Arbor.Depth.Sector
open Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Arbor.Depth.Wave
variable {c e₀ j₀ t₀ r₀:ZMod 3} {α β:F→F}

theorem price (D:Data z α β) (H:Feasible 3 (a+3) (a+3+(b+1)) z) (P₁:¬Active (root 3 z))
    (S:divided α β) (B:1≤b):
    ∃i j:F,∀x<3^(a+1),
      4*3^(a+1)+9*waste 3 (a+1) b (child (child z i) j) x≤
        waste 3 (a+3) b z (put i (put j x)):=by
  obtain ⟨i,s,N,L⟩:=biased S
  obtain ⟨j,l,O,E,J⟩:=D.twins i
  obtain ⟨u,v,Y,U⟩:=S.2.2 s N
  obtain ⟨k,_,K⟩:=D.crossing H.lip P₁ Y s
  rw [U] at K
  have G:=D.charge H.lip P₁ i j s
  rw [J,L] at G
  refine ⟨i,j,?_⟩
  intro x X
  have M:=second_gap (H.raise_height (Nat.le_add_right _ 3)) P₁ N
    (show cross 1 1 s z i j.val≠0 by omega) (D.active S i) X u k
  rw [G,K] at M
  norm_num only at M
  have W:=waste_active (H.restrict i) (D.active S i) O E X b
  rw [show a+1+1=a+2 by omega] at W
  have Z:=D.add H P₁ S N B i (put j x)
  omega

theorem price_wide (D:Data z α β) (H:Feasible 3 (a+5) (a+5+(b+1)) z)
    (P₁:¬Active (root 3 z)) (S:divided α β):
    ∃x<3^(a+5),252*3^a≤waste 3 (a+5) b z x:=by
  have B:=supported (a:=a+2) H
  obtain ⟨i,j,V⟩:=price (a:=a+2) D H P₁ S (by omega)
  rw [show a+5+(b+1)=a+3+(b+1)+1+1 by omega] at H
  obtain ⟨x,X,W⟩:=short_all ((H.restrict i).restrict j)
  refine ⟨_,put_lt i (put_lt j X),le_trans ?_ (V _ X)⟩
  rw [show a+2+1=a+3 by omega,pow_add]
  norm_num only
  omega

end Torus.Pencil.Arbor.Depth.Stream
