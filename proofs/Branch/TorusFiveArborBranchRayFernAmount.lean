import TorusFiveArborBranchRayFernUp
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


theorem Limits.neighbor (G:Limits N L) (I:i≠l) (O:A≠B) (Y:A≠C) (Z:B≠C)
    (Q:(L i).win A=N) (N₀:0<N) (V:0<(merge L).win B) (U:0<(L i).seen C):
    0<(L l).win B:=by
  obtain ⟨h,K,J⟩:=Torus.Pencil.Trio.other I
  have P:0<(merge L).win A:=by
    simp only [merge,Braid.row _ I J.symm K.symm];omega
  have R:=G.rules.omit O Y Z P V
  have :=(G.parts O Y Z R i).1
  have :=(G.parts O Y Z R l).1
  have :=G.last l h i A B C K.symm I.symm J O Y Z U
  simp only [merge,Braid.row _ I J.symm K.symm] at V
  omega

theorem Rows.exposure (G:Rows a z f L) (H:Feasible 3 (a+2) n z)
    (T:Tint 3 (a+2) (a+1) z f)
    (O:A≠B) (Q:(L i).win A=3^a) (V:0<(merge L).win B)
    (U:¬Binary (a+1) (f ∘ put i) A B)
    (R:r≠0) (X:x<3^(a+1)) (C₀:f (put i x)=A):
    3*Torus.Tree.load (a+1) (a+1) r (child z i) x<2*3^a:=by
  obtain ⟨C,Z,Y⟩:=Torus.Pencil.Trio.other O
  have S:0<(L i).seen C:=by
    by_contra! R₁
    apply U
    intro w W
    by_contra U₁
    have D:f (put i w)=C:=by
      rcases (show ∀A B C v:F,A≠B → A≠C → B≠C → v=A ∨ v=B ∨ v=C by decide)
        A B C (f (put i w)) O Y.symm Z.symm with P|P|P
      · exact (U₁ (.inl P)).elim
      · exact (U₁ (.inr P)).elim
      exact P
    have P:0<groupSize 3 (a+1) (f ∘ put i) C:=card_pos.mpr
      ⟨w,mem_filter.mpr ⟨mem_range.mpr W,D⟩⟩
    rw [(G i).model.count] at P
    have :=(G i).model.scale.small C
    omega
  let l:=i-(A-B)/r
  have E:l≠i:=by simp [l,div_ne_zero (sub_ne_zero.mpr O) R]
  have F₁:A-B=r*(i-l):=by
    rw [show i-l=(A-B)/r from sub_sub_cancel _ _,mul_div_cancel₀ _ R]
  have K:=(G.limits H T).neighbor E.symm O Y.symm Z.symm Q (by positivity) V S
  have D₁:=Matrix.anchor_count T (i:=i) X C₀ E (r:=r) (U₀:=B) (by linear_combination -F₁)
  rw [(G l).model.count] at D₁
  have :=(G l).above B K
  have D₂:=load_any (d:=a+1) H.free (put_lt i X) R
  rw [load_step H.lip,pow_succ'] at D₂
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Fern
