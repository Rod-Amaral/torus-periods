import TorusFiveArborBranchRayFirthModel
namespace Torus.Pencil.Arbor.Depth.BranchRay.Fen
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


theorem projected (H:Feasible 3 (m+1) n z) (T:Tint 3 (m+1) d z f) (I:l≠i)
    (Y:y<3^m) (R:r≠0) (E:A-f (put l y)=r*(i-l)):
    Ray m d (child z i) (f ∘ put i) A r:=by
  intro x X D j J U S W
  obtain ⟨L,P⟩:=Ray.pre H.lip i S W
  rw [←card_image_of_injective U (put_injective i),show m-(j+1)=m+1-(j+1+1) by omega]
  obtain ⟨M,Z⟩:=Sector.aim T X Y D rfl E I
  exact Sector.projection H.free (put_lt l Y) M R Z (by omega) (by omega) L P

structure Curtain (a n D:ℕ) (z:ℕ→ℤ) (f:ℕ→F):Prop where
  grid:Plane 1 a n z f
  room:∀A:F,OpenLevels 3 (1+a) a D z f A
  screen:∀A:F,∀d:ℕ,a<d→d<D→∃r:F,r≠0 ∧ Ray (1+a+1) d z f A r

theorem start (G:Plane 1 a n z f):Curtain a n (a+1) z f:=
  ⟨G,fun _ _ W K=>by omega,fun _ _ W K=>by omega⟩

theorem Curtain.down (G:Curtain (a+1) (n+1) D z f) (i:F):
    Curtain a n D (child z i) (f ∘ put i):=by
  have P (A:F):∃y<3^(1+a+1),f (put (i+1) y)≠A:=(G.grid.down (i+1)).different A
  refine ⟨G.grid.down i,?_,?_⟩
  · intro A
    obtain ⟨y,Y,N⟩:=P A
    exact (G.room A).step G.grid.good G.grid.tint ⟨i+1,by simp,y,Y,N⟩
  intro A d L U
  have H:=G.grid.good
  by_cases K:d=a+1
  · subst d
    obtain ⟨y,Y,N⟩:=P A
    let l:=i+1
    have I:l≠i:=by simp [l]
    let r:=(A-f (put l y))/(i-l)
    have R:r≠0:=div_ne_zero (sub_ne_zero.mpr N.symm) (sub_ne_zero.mpr I.symm)
    have E:A-f (put l y)=r*(i-l):=(div_mul_cancel₀ _ (sub_ne_zero.mpr I.symm)).symm
    exact ⟨r,R,projected H G.grid.tint I Y R E⟩
  obtain ⟨r,R,V⟩:=G.screen A d (by omega) U
  exact ⟨r,R,V.down H.lip i⟩

theorem Curtain.dense (G:Curtain a n D z f)
    (V:∀i:F,3^(1+a)<2*matrix f (1+a) i A)
    (M:∀i:F,PartialPrefix 3 (1+a) D (child z i) (f ∘ put i) A)
    (J:a<D):PartialPrefix 3 (1+a+1) D z f A:=by
  suffices E:∀d:ℕ,a<d→d≤D→PartialPrefix 3 (1+a+1) d z f A from E D J le_rfl
  intro d U
  induction d,U using Nat.le_induction with
  | base=>exact fun _=>agree_digit G.grid.tint A
  | succ d U ih=>
    intro L
    have P:=ih (by omega)
    obtain ⟨r,R,K⟩:=G.screen A d U L
    apply (K.screen P).uniform R G.grid.good P V
    intro i
    apply stripe_whole G.grid.good.lip
    · exact fun x X E y Y C=>(pow_dvd_pow _ (show d≤D by omega)).trans (M i _ X E _ Y C)
    have K₁:=V i;have :=Nat.pow_pos (by decide:0<3) (n:=1+a);omega

end Torus.Pencil.Arbor.Depth.BranchRay.Fen
