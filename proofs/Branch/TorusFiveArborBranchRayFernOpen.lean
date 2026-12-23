import TorusFiveArborBranchRayFernDense
namespace Torus.Pencil.Arbor.Depth.BranchRay.Fern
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


theorem Limits.present (G:Limits N L) (I:i≠l) (O:A≠B)
    (X:0<(L i).win A) (V:0<(merge L).win B):0<(L l).seen B:=by
  obtain ⟨C,Z,Y⟩:=Torus.Pencil.Trio.other O
  obtain ⟨h,K,J⟩:=Torus.Pencil.Trio.other I
  by_contra! R
  have P₁:(L l).seen C=N:=(G.scale l).avoid O Y.symm Z.symm (by
    have :=(G.scale l).room A;omega)
  have :=(G.scale l).small B
  have D₁:=G.rules.first i h l A B C J.symm I K O Y.symm Z.symm X
  have P:0<(merge L).win A:=by
    simp only [merge,Braid.row _ I J.symm K.symm]
    omega
  have Q:=G.rules.omit O Y.symm Z.symm P V
  have :=(G.scale i).small A
  have :=(G.scale i).room A
  have E:=(G.parts O Y.symm Z.symm Q h).1
  have F₁:=G.rules.first h i l A B C J K I O Y.symm Z.symm (by omega)
  simp only [merge,Braid.row _ I J.symm K.symm] at V
  omega

theorem Limits.visible (G:Limits (3^a) L) (V:∀i:F,Quorum.Model a (f ∘ put i) (L i))
    (O:A≠B) (X:0<(L i).win A) (Q:0<(merge L).win B):
    Visible 3 (a+1) f i A:=by
  apply Visible.of_common O
  intro l P
  obtain ⟨x,W⟩:=((V l).seen B).point (G.present P.symm O X Q)
  exact ⟨_,W.1,W.2.1⟩

theorem Limits.load (G:Limits (3^a) L) (V:∀i:F,Quorum.Model a (f ∘ put i) (L i))
    (H:Feasible 3 (a+2) n z) (T:Tint 3 (a+2) d z f)
    (O:A≠B) (X:0<(L i).win A) (Q:0<(merge L).win B)
    (R:r≠0) (Y:x<3^(a+1)) (C:f (put i x)=A):load (a+1) d r (child z i) x<3^a:=by
  obtain ⟨l,E,w,W,D⟩:=G.visible V O X Q r R
  have E₁:0<groupSize 3 (a+1) (f ∘ put l) (f (put l w)):=card_pos.mpr
    ⟨w,mem_filter.mpr ⟨mem_range.mpr W,show f (put l w)=f (put l w) from rfl⟩⟩
  have K:=Matrix.anchor_count T (i:=i) Y C E (r:=r) (U₀:=f (put l w)) (by linear_combination -D)
  have L₁:=load_any (d:=d) H.free (put_lt i Y) R
  rw [load_step H.lip,pow_succ'] at L₁
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Fern
