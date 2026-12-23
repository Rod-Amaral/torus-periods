import TorusFiveArborBranchRayHarborConclusion
namespace Torus.Pencil.Arbor.Depth.BranchRay.Haven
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
open Torus.Pencil.Arbor.Depth.Shoal
open Torus.Pencil.Arbor.Depth.BranchRay.Ferry
open Torus.Pencil.Arbor.Depth.BranchRay.Forest
open Torus.Pencil.Arbor.Depth.BranchRay.Forge
open Torus.Pencil.Arbor.Depth.BranchRay.Foray
open Torus.Pencil.Arbor.Depth.BranchRay.Glen
open Torus.Pencil.Arbor.Depth.BranchRay.Moment
open Torus.Pencil.Arbor.Depth.BranchRay.Glass
open Torus.Pencil.Arbor.Depth.Confluence
open Torus.Pencil.Arbor.Depth.BranchRay.Gate
open Torus.Pencil.Arbor.Depth.BranchRay.Gulf
open Torus.Pencil.Arbor.Depth.BranchRay.Glade
open Torus.Pencil.Arbor.Depth.BranchRay.Grotto
variable {δ:ℕ}
open Torus.Pencil.Arbor.Depth.BranchRay.Gale
open Torus.Pencil.Arbor.Depth.BranchRay.Guyot
open Torus.Pencil.Arbor.Depth.Reciprocal
open Torus.Pencil.Arbor.Depth.BranchRay.Harbor

/-- A projected ternary array whose rows are uniformly repeated triples
has the same multiset in every row, at any common multiplicity. -/
theorem align (H:Feasible 3 (m+2) n z) (T:Tint 3 (m+2) d z f)
    (Q:FlatView 3 (m+2) d q 2 z) (R:(q:F)≠0)
    (E:∀j:F,∃a b:F,∀u:F,matrix f (m+1) j u=3^m*Pure.count a b u):
    ∃a b:F,∀j u:F,matrix f (m+1) j u=3^m*Pure.count a b u:=by
  choose a b W using E
  let r:F:=q
  have P (u:F):Pure.count (a 0) (b 0) u+Pure.count (a 1) (b 1) (u+r)+
      Pure.count (a 2) (b 2) (u-r)≤3:=by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide:0<3) (n:=m))
    have L:=Harbor.row Q T (rfl:(q:F)=r) 0 u
    rw [Matrix.rays,zero_add,show (0:F)-1=2 by decide,W,W,W,pow_succ] at L
    rw [mul_add,mul_add,add_assoc]
    exact L.le
  have J (j u:F) (V:0<Pure.count (a j) (b j) u):
      Pure.count (a (j+1)) (b (j+1)) (u-r)+Pure.count (a (j-1)) (b (j-1)) (u+r)≤3:=by
    have D:0<matrix f (m+1) j u:=by rw [W];positivity
    obtain ⟨x,X,C⟩:=Wave.present_iff.mpr D
    have K:=load_any (d:=d) H.free (put_lt j X) (neg_ne_zero.mpr R)
    rw [load_step H.lip] at K
    have B₁:=cross_two T (i:=j) (A:=u) X C (-r)
    rw [←sub_eq_add_neg,sub_neg_eq_add] at B₁
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide:0<3) (n:=m))
    rw [mul_add,←W,←W,←pow_succ]
    exact B₁.trans ((Nat.le_add_right _ _).trans K)
  have L:=Pure.finite (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) r
  rw [Pure.tri_eta,Pure.tri_eta] at L
  obtain ⟨D,Y⟩:=L R P J
  exact ⟨a 0,b 0,fun j u=>by rw [W,D j,Y j]⟩

theorem nine (H:Feasible 3 2 (n+1) z) (T:Tint 3 2 (d+1) z f)
    (Q:FlatView 3 2 (d+1) q 2 z) (R:(q:F)≠0):
    ∃a b:F,∀j u:F,matrix f 1 j u=Pure.count a b u:=by
  suffices E:∀j:F,∃a b:F,∀u:F,matrix f 1 j u=3^0*Pure.count a b u by
    simpa using align (m:=0) H T Q R E
  intro j
  obtain ⟨a,b,_,_,V⟩:=Pure.trio_pair (H.restrict j) (T.down H.lip j)
  exact ⟨a,b,fun u=>by rw [pow_zero,one_mul];exact V u⟩
end Torus.Pencil.Arbor.Depth.BranchRay.Haven
