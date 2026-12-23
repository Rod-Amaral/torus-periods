import TorusFiveArborBranchRayFjordFifteen
namespace Torus.Pencil.Arbor.Depth.BranchRay.Fjord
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
open Torus.Pencil.Arbor.Depth.Quorum
open Torus.Pencil.Arbor.Depth.Chord
variable {l' C U₀ V₀:F} {N J₀ M M₀ b' x' y':ℕ}
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 5000
variable {V:Finset ℕ}
variable {L:F→Quorum.Poll} {D₀:Quorum.Poll}
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
open Torus.Pencil.Arbor.Depth.BranchRay.Zebra
variable {M₁:F→F→ℕ}
open Torus.Chain.Canopy.Last
open Torus.Pencil.Arbor.Depth.BranchRay.Fern
open Torus.Pencil.Arbor.Depth.BranchRay.Thicket
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.Jetty
variable {κ:F→F}
open Torus.Pencil.Arbor.Depth.BranchRay.Frost
open Torus.Pencil.Arbor.Depth.BranchRay.Floe
open Torus.Pencil.Arbor.Depth.BranchRay.Ice
open Torus.Pencil.Arbor.Depth.BranchRay.Rime
variable {u₀ v₀:ℤ} {I J O α β γ:F}
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Porch
variable {h₀ h₁:F}
open Torus.Pencil.Arbor.Depth.BranchRay.Frostline
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {σ:ℕ→ℕ} {Z:ℕ→ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Firth
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ m₁ m₂ m₃:ℕ}
open Torus.Pencil.Arbor.Depth.BranchRay.Fen

theorem fortyfive (G:Atlas z f A B C) (i l:F) (R:r≠0)
    (X:x<3^4) (K:localf f i l x=A):
    rays (Orchard.bins 4 (f ∘ put i) (tint 3 4 (child z i)) A)
      l (tint 3 4 (child z i) (put l x)) r≤45:=by
  have P:=agree_digit (G.grid.down i).tint A
  have L:=Peak.limit G.grid.good G.grid.tint R (i:=i) (put_lt l X) K
  have W:=pair_rays G.ne G.left G.right R G.swap.hundred
    (fun o:F=>show 0≤matrix f 5 o C from Nat.zero_le _) i
  have E:=Orchard.cross_bins P (i:=l) X K rfl r
  rw [load_step (G.grid.down i).good.lip] at L
  norm_num only [Nat.reducePow,Nat.reduceAdd] at *
  omega

theorem reject (G:Atlas z f A B C) (i l:F)
    (Q:42≤groupSize 3 4 (localf f i l) A) (K:matrix (localf f i l) 3 h A=15)
    (P:PartialPrefix 3 4 5 (localz z i l) (localf f i l) A):False:=by
  obtain ⟨x,X,D,U⟩:=charge81 G i l Q K P
  have H:Lip 3 (child z i):=(G.grid.down i).good.lip
  have T:=agree_digit (G.grid.down i).tint A
  have R:=Rime.ray_tail H T (i:=l) X D rfl 2
  have V:=G.ceiling i G.hundred (put_lt l X) D
  let b:=tint 3 4 (child z i) (put l x)
  have L:=ray_total 4 (f ∘ put i) (tint 3 4 (child z i)) A l b
  rw [row_sum (i:=l) 4 (f ∘ put i) A zero_ne_one] at L
  have M:=fortyfive G i l one_ne_zero X D
  have N:=fortyfive G i l (by decide:(2:F)≠0) X D
  have O:=G.many i (l+1);have O₁:=G.many i (l-1)
  have J:Fixed 4 4 (child z i) (f ∘ put i) A l b:=by
    obtain ⟨e,Y⟩:=stripe_whole (d:=4) H (i:=l)
      (fun _ W C _ Z E=>(pow_dvd_pow _ (show 4≤5 by decide)).trans (P _ W C _ Z E)) (by
        change 0<groupSize 3 4 (localf f i l) A;omega)
    intro y W E
    exact (stripe_eq Y W E).trans (stripe_eq Y X D).symm
  have F₁:=mirror_pos H T J X D (r:=1)
  have F₂:=mirror_pos H T J X D (r:=2)
  have Y:=(window G.grid i).budget.three (put_lt l X)
  rw [flow_parts] at Y
  unfold matrix at *
  norm_num only [Nat.reduceAdd,Nat.reducePow,localz,localf,b] at *
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Fjord
