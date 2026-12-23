import TorusFiveArborLandingCount
namespace Torus.Pencil.Arbor.Depth.Landing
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
open Torus.Pencil.Arbor.Depth.BranchRay
variable {C₀ C₁:F}
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open Torus.Pencil.Arbor.Depth.Jetty
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Shoal

theorem exclude (G:Port z f A B) (BB:Both z f A)
    (S:Solid 3 2 (f ∘ put i) A) (D:¬Solid 3 3 f A):False:=by
  by_cases L:∀u:F,0<groupSize 3 3 f u
  · obtain ⟨h,H,W⟩:=Bower.twin G.good G.tint S L
    obtain ⟨l,N,_,x,X,C⟩:=Bower.third_witness S W (L B) G.ne
    obtain ⟨a,b,e,D'⟩:=one_classify G S N X C
    have J:=one_unequal G S N X C D'
    exact one_isolated G BB S D' J N X C H W
  push Not at L
  obtain ⟨u,U⟩:=L
  have K (x:ℕ) (X:x<3^3):f x≠u:=by
    intro E
    have P:0<groupSize 3 3 f u:=card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_range.mpr X,E⟩⟩
    omega
  unfold Solid at D
  push Not at D
  obtain ⟨y,Y,P⟩:=D
  have V:Binary 3 f A (f y):=by
    intro w W
    exact (show ∀u a b c:F,a≠u → b≠u → c≠u → b≠a → c=a ∨ c=b by decide)
      u A _ _ (by rw [←S 0 (by decide)];exact K _ (put_lt i (by decide:0<3^2))) (K y Y) (K w W) P
  obtain ⟨l,x,X,rfl⟩:=breakdown Y
  have N:l≠i:=by rintro rfl;exact P (S _ X)
  exact binary_reject (G.change P.symm) BB V S N X rfl

end Torus.Pencil.Arbor.Depth.Landing
