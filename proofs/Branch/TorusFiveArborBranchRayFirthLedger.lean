import TorusFiveArborBranchRayFirthReduce
namespace Torus.Pencil.Arbor.Depth.BranchRay.Firth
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

theorem closed (G:Rows a z f L) (H:Beam (a+2) (a+1) z)
    (T:Tint 3 (a+2) (a+1) z f)
    (I:i≠l) (J:i≠h) (K:l≠h) (O:A≠B) (Y:A≠C) (Z:B≠C)
    (X:(L i).win A=3^a) (D:0<(L l).win B) (E:0<(L h).seen C):False:=by
  obtain ⟨r,R,P,Q⟩:=Lens.different3 h i l C A B J K I Y.symm Z O.symm
  obtain ⟨x,W⟩:=((G h).model.seen C).point E
  have V₁:=T.count (i:=h) W.1 W.2.1 J P
  have V₂:=T.count (i:=h) W.1 W.2.1 K Q
  have P₁:=H.cap (put_lt h W.1) R
  rw [load_step H.lip] at P₁
  have V₃:mass 3 (a+1) (a+1) z h x r i+mass 3 (a+1) (a+1) z h x r l≤
      cross (a+1) (a+1) r z h x:=by
    unfold cross
    rw [Braid.row _ I J K]
    exact Nat.le_add_right _ _
  rw [(G i).model.count,X,(G i).model.scale.one X] at V₁
  rw [(G l).model.count] at V₂
  rw [pow_succ'] at P₁
  have :=(G l).above B D
  omega

theorem limits (G:Rows a z f L) (H:Beam (a+2) (a+1) z)
    (T:Tint 3 (a+2) (a+1) z f):Fern.Limits (3^a) L:=by
  refine ⟨fun i=>(G i).model.scale,fun i=>(G i).above,?_,?_⟩
  · intro i l h A B C I J K O Y Z P
    have D:=(G i).most A
    have E:=(G l).most B
    by_cases X:(L i).win A=3^a
    · by_contra! R;exact closed G H T I J K O Y Z X (by omega) P
    by_cases U:(L l).win B=3^a
    · by_contra! R;exact closed G H T I.symm K J O.symm Z Y U (by omega) P
    obtain ⟨x,V⟩:=((G h).model.seen C).point P
    exact second H T (((G i).fit A (by omega)).strong H.lip) (((G l).fit B (by omega)).strong H.lip)
      J.symm K.symm I Y.symm Z.symm O V ((G i).model.win A) ((G l).model.win B)
  intro i l h A B C I J K O Y Z P X U
  exact first H T (((G i).fit A (by omega)).strong H.lip) (((G l).fit B (by omega)).strong H.lip)
    I J K O Y Z ((G i).model.win A) ((G l).model.win B) ((G h).model.seen C) U P

theorem small (G:Fern.Limits (3^a) L) (V:∀i:F,Quorum.Model a (f ∘ put i) (L i))
    (H:Beam (a+2) d z) (T:Tint 3 (a+2) d z f)
    (O:A≠B) (X:0<(L i).win A) (Q:0<(merge L).win B)
    (R:r≠0) (Y:x<3^(a+1)) (C:f (put i x)=A):load (a+1) d r (child z i) x<3^a:=by
  obtain ⟨l,E,w,W,D⟩:=G.visible V O X Q r R
  have E₁:0<groupSize 3 (a+1) (f ∘ put l) (f (put l w)):=card_pos.mpr
    ⟨w,mem_filter.mpr ⟨mem_range.mpr W,show f (put l w)=f (put l w) from rfl⟩⟩
  have K:=Matrix.anchor_count T (i:=i) Y C E (r:=r) (U₀:=f (put l w)) (by linear_combination -D)
  have L₁:=H.cap (put_lt i Y) R
  rw [load_step H.lip,pow_succ'] at L₁
  omega

theorem up (G:Rows a z f L) (H:Beam (a+2) (a+1) z)
    (T:Tint 3 (a+2) (a+1) z f) (Q:Rescue a z f L):Ledger (a+1) z f (merge L):=by
  have K:=limits G H T
  have V (i:F):Quorum.Model a (f ∘ put i) (L i):=(G i).model
  refine ⟨Quorum.Model.join V K.rules,by rw [pow_succ'];exact K.dense,?_⟩
  intro A Z
  obtain ⟨B,O,W⟩:∃B:F,A≠B ∧ 0<(merge L).win B:=by
    by_contra! R
    have I:A≠A+1:=by simp
    have J:A≠A-1:=Ne.symm (by simp)
    have E:A+1≠A-1:=(show ∀A:F,A+1≠A-1 by decide) _
    have M:=K.rules.scale.mass
    rw [Braid.row _ I J E] at M
    have :=R _ I;have :=R _ J
    rw [pow_succ'] at Z
    omega
  apply Fit.join H.lip
  intro i
  by_cases P:0<(L i).win A
  · have U:Fit a (a+1) (child z i) (f ∘ put i) A:=by
      rcases lt_or_eq_of_le ((G i).most A) with D|D
      · exact (G i).fit A D
      exact Q i A B O D W
    exact U.raise (fun _ R _ X C=>small K V H T O P W R X C)
  exact fit_zero (G i).model (by omega)

theorem exposure (G:Rows a z f L) (H:Beam (a+2) (a+1) z)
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
  have K:=(limits G H T).neighbor E.symm O Y.symm Z.symm Q (by positivity) V S
  have D₁:=Matrix.anchor_count T (i:=i) X C₀ E (r:=r) (U₀:=B) (by linear_combination -F₁)
  rw [(G l).model.count] at D₁
  have :=(G l).above B K
  have D₂:=H.cap (put_lt i X) R
  rw [load_step H.lip,pow_succ'] at D₂
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Firth
