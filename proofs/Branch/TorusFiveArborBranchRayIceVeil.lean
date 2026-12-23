import TorusFiveArborBranchRayIceRay
namespace Torus.Pencil.Arbor.Depth.BranchRay.Ice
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


theorem Ray.screen (M:Ray (m+1) d z f A r) (P:PartialPrefix 3 (m+1) d z f A):
    Screened m d z f A r:=by
  intro U Q V
  by_cases K:U.Nonempty
  · obtain ⟨x,X⟩:=K
    rw [show m=m+1-(0+1) by omega]
    apply M _ (Q _ X).1 (Q _ X).2 0 (by omega) U (fun _ Y=>mem_range.mpr (Q _ Y).1)
    intro y Y
    refine ⟨by simp,?_⟩
    apply tint_match (d:=d) (j:=0)
      (by rw [zero_add];exact P _ (Q _ X).1 (Q _ X).2 _ (Q _ Y).1 (Q _ Y).2)
      (by rw [pow_zero,one_mul])
    simpa using V _ X _ Y
  rw [not_nonempty_iff_eq_empty.mp K,card_empty];exact Nat.zero_le _

def Veil (a D:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A:F):Prop:=
  ∀d:ℕ,a<d→d<D→∃r:F,r≠0 ∧ Ray (a+1) d z f A r

theorem Veil.down (W:Veil (a+1) D z f A) (Q:OpenTips (a+1) f)
    (H:Feasible 3 (a+2) n z) (T:Tint 3 (a+2) (a+1) z f) (i:F):
    Veil a D (child z i) (f ∘ put i) A:=by
  intro d K U
  by_cases L:d=a+1
  · subst d
    exact Ray.visible (by omega) Q H T i A
  obtain ⟨r,R,V⟩:=W d (by omega) U
  exact ⟨r,R,V.down H.lip i⟩

theorem Veil.dense (W:Veil (a+1) D z f A)
    (H:Feasible 3 (a+2) n z) (T:Tint 3 (a+2) (a+1) z f)
    (V:∀i:F,3^(a+1)<2*matrix f (a+1) i A)
    (M:∀i:F,PartialPrefix 3 (a+1) D (child z i) (f ∘ put i) A)
    (J:a+1<D):PartialPrefix 3 (a+2) D z f A:=by
  suffices E:∀d:ℕ,a+1<d→d≤D→PartialPrefix 3 (a+2) d z f A from E D J le_rfl
  intro d U
  induction d,U using Nat.le_induction with
  | base=>exact fun _=>agree_digit T A
  | succ d U ih=>
    intro L
    have P:=ih (by omega)
    obtain ⟨r,R,K⟩:=W d U L
    apply (K.screen P).uniform R H P V
    intro i
    apply stripe_whole H.lip
    · exact fun x X E y Y C=>(pow_dvd_pow _ (show d≤D by omega)).trans (M i _ X E _ Y C)
    have :=V i;have :=Nat.pow_pos (by decide:0<3) (n:=a);omega

theorem Veil.full (W:Veil a D z f A) (Q:OpenTips a f)
    (H:Feasible 3 (a+1) n z) (T:Tint 3 (a+1) a z f) (J:a<D)
    (K:groupSize 3 (a+1) f A=2*3^a) (F₁:Fit a D z f A):Gain (a+1) D z f A:=by
  induction a generalizing z f n with
  | zero=>
    refine ⟨?_,fun _=>trivial⟩
    intro x X C y Y E
    have :=F₁ _ X C _ Y E (by simp)
    rw [zero_add] at this
    exact this
  | succ a ih=>
    have h₁:=H.high_odd (by decide)
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    have P (i:F):Gain (a+1) D (child z i) (f ∘ put i) A:=
      ih (W.down Q H T i) (Q.down i) (H.restrict i) (T.down H.lip i) (by omega)
        (Q.level K i) (subfit H.lip F₁ i)
    refine ⟨W.dense H T ?_ (fun i=>(P i).share) J,P⟩
    intro i
    rw [Q.level K i,pow_succ']
    have :=Nat.pow_pos (by decide:0<3) (n:=a)
    omega

end Torus.Pencil.Arbor.Depth.BranchRay.Ice
