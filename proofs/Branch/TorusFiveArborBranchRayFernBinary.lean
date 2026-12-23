import TorusFiveArborBranchRayFernAmount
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
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled


theorem colored {a:ℕ} (Q:¬ConstantClass (a+1) a f) (V:Binary (a+1) f A B):
    ∃y<3^(a+1),f y=B:=by
  by_contra! L
  have P:Solid 3 (a+1) f A:=fun _ Y=>(V _ Y).resolve_right (L _ Y)
  have J:0<3^(a+1):=by positivity
  exact Q ⟨0,J,fun _ Y _=>(P _ Y).trans (P _ J).symm⟩

theorem binary {a:ℕ} (H:Feasible 3 (a+1) n z) (T:Tint 3 (a+1) a z f)
    (Q:¬ConstantClass (a+1) a f) (V:Binary (a+1) f A B) (N₁:A≠B):
    Fit a (a+1) z f A:=by
  induction a generalizing n z f with
  | zero=>exact fun _ X C _ Y D _=>(T.diff X Y).mp (C.trans D.symm)
  | succ a ih=>
    have h₁:=H.high_odd (by decide)
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    have U (i:F):¬ConstantClass (a+1) a (f ∘ put i):=fun D=>Q (D.up (i:=i))
    apply Fit.join H.lip
    intro i
    have D:=ih (H.restrict i) (T.down H.lip i) (U i) (V.down i)
    apply D.raise
    intro r R x X C
    obtain ⟨l,E,w,W,D₁⟩:=Visible.of_common (I:=i) N₁
      (fun l _=>colored (U l) (V.down l)) r R
    have E₁:0<groupSize 3 (a+1) (f ∘ put l) (f (put l w)):=card_pos.mpr
      ⟨w,mem_filter.mpr ⟨mem_range.mpr W,show f (put l w)=f (put l w) from rfl⟩⟩
    have K:=Matrix.anchor_count T (i:=i) X C E (r:=r) (A:=A) (U₀:=f (put l w))
      (by linear_combination -D₁)
    have L₁:=load_any (d:=a+1) H.free (put_lt i X) R
    rw [load_step H.lip,pow_succ'] at L₁
    omega

end Torus.Pencil.Arbor.Depth.BranchRay.Fern
