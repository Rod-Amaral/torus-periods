import TorusFiveArborFlareTake
namespace Torus.Pencil.Arbor.Depth.Flare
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
open Torus.Pencil.Arbor.Depth.Wave Torus.Pencil.Arbor.Depth.Trail
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay
open Torus.Pencil.Arbor.Depth.Duet
variable {N H₀:ℕ} {a₁ a₂ j₀:ZMod 3} {δ:F→F}
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open Torus.Pencil.Arbor.Depth.Braid Torus.Pencil.Arbor.Depth.Trine
variable {c:ℕ}

theorem row_height (H:Feasible 3 (k+a+3) (2*(k+a+3)+c) z) (T:Tint 3 (k+a+3) (a+2) z f)
    (G:∀l:F,Pair k (a+1) (f ∘ put l) (δ l)):
    a+2+min k 2≤2*c:=by
  have B₁:=board (t:=a+1) H T G
  rcases B₁.fork with A|⟨i,I,J⟩
  · have L (l:F):Pair k (a+1) (f ∘ put l) (δ 0):=A l ▸ G l
    obtain ⟨u,v,N,R,S⟩:∃u v:F,u≠v ∧ u≠δ 0 ∧ v≠δ 0:=
      (by decide:∀w:F,∃u v:F,u≠v ∧ u≠w ∧ v≠w) (δ 0)
    have D:groupSize 3 (k+a+3) f (δ 0)=0:=by
      rw [sizes]
      exact sum_eq_zero (fun i _=>(L i).absent)
    exact Trail.height (k:=k) (t:=a+2) H T (absent_binary D N R S) N (fun i=>(L i).mixed _ R)
  obtain ⟨u,v,w,K⟩:=B₁.corner I J
  have Y:=corner_route (a:=a) (k:=k) K H T G
  apply toll (t:=a+1) H T Y K.majority
  rw [row_sum (i:=i) _ f _ (by decide:(0:F)≠1)]
  have Z (l:F) (N:l≠i):3^(k+(a+1))≤groupSize 3 (k+(a+1)+1) (f ∘ put l) u:=
    ((G l).mixed _ (by rw [K.other l N];exact K.dist.1)).count.1
  have:=Z (i+1) (by simp)
  have:=Z (i-1) (by simp)
  omega

theorem height (H:Feasible 3 (k+a+3) (2*(k+a+3)+c) z) (T:Tint 3 (k+a+3) (a+2) z f)
    (J:∀i:F,∃w:F,groupSize 3 (k+a+2) (f ∘ put i) w=0)
    (Q:¬ConstantClass (k+a+3) (a+2) f):a+2+min k 2≤2*c:=by
  choose δ W using J
  apply row_height (δ:=δ) H T
  intro i
  exact pair (Lip.sub H.lip i) (T.down H.lip i) (W i) (fun Z=>Q (Z.up (i:=i)))

end Torus.Pencil.Arbor.Depth.Flare
