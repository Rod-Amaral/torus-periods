import TorusFiveArborBranchRayFirthPanel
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
open Torus.Pencil.Arbor.Depth.BranchRay.Pure


theorem Plane.busy (G:Plane k 1 n z f) (V:4≤groupSize 3 2 f A):
    ∃i:F,matrix f 1 i A=2 ∧ PartialPrefix 3 1 2 (child z i) (f ∘ put i) A:=by
  obtain ⟨i,X,R⟩:=G.table.2.2 A V
  refine ⟨i,X,?_⟩
  apply Peak.raise (agree_digit (G.low.down G.good.lip i) A)
  intro r E y Y C
  have K:=(G.beam (d:=1) (by decide)).cap (put_lt i Y) E
  rw [load_step G.good.lip] at K
  have N:0<cross 1 1 r z i y:=lt_of_lt_of_le (Peak.positive R E) (cross_two G.low Y C r)
  norm_num at K ⊢;omega

theorem Plane.gather (G:Plane k 1 n z f) (V:4≤groupSize 3 2 f A)
    (D:∀r:F,r≠0 → ∀x<3^2,f x=A → load 2 2 r z x<2):
    PartialPrefix 3 2 3 z f A:=by
  obtain ⟨i,X,P⟩:=G.busy V
  unfold matrix at X
  apply Peak.gather G.good.lip (agree_digit G.low A) P (by omega)
  rw [X];exact D

theorem Plane.binary (G:Plane k a n z f) (V:Binary (a+1) f A B) (O:A≠B):
    Fit a (a+1) z f A:=by
  induction a generalizing n z f with
  | zero=>exact fun _ X C _ Y D _=>(G.low.diff X Y).mp (C.trans D.symm)
  | succ a ih=>
    have h₁:=G.good.high_odd (by decide)
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    apply Fit.join G.good.lip
    intro i
    apply (ih (G.down i) (V.down i)).raise
    intro r R x X C
    obtain ⟨l,E,w,W,D₁⟩:=Visible.of_common (I:=i) O
      (fun l _=>Fern.colored (G.down l).tips (V.down l)) r R
    have E₁:0<groupSize 3 (a+1) (f ∘ put l) (f (put l w)):=card_pos.mpr
      ⟨w,mem_filter.mpr ⟨mem_range.mpr W,show f (put l w)=f (put l w) from rfl⟩⟩
    have K:=Matrix.anchor_count G.low (i:=i) X C E (r:=r) (A:=A) (U₀:=f (put l w))
      (by linear_combination -D₁)
    have L₁:=(G.beam (d:=a+1) (by omega)).cap (put_lt i X) R
    rw [load_step G.good.lip,pow_succ'] at L₁
    omega

theorem Plane.board (G:Plane k 2 n z f):∃D:Quorum.Poll,Ledger 2 z f D:=by
  have h₁:=G.good.high_odd (by decide)
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  choose L E using fun i:F=>(G.down i).pairs
  have K:Rows 1 z f L:=E
  have H:=G.beam (d:=2) (by decide)
  refine ⟨_,Firth.up K H G.low ?_⟩
  intro i A B O J W
  by_cases U:Binary 2 (f ∘ put i) A B
  · exact (G.down i).binary U O
  have D:=K.uniform J
  have V:PartialPrefix 3 2 3 (child z i) (f ∘ put i) A:=by
    apply (G.down i).gather (by norm_num at D;omega)
    intro r R x X C
    have :=exposure K H G.low O J W U R X C
    norm_num at this ⊢
    omega
  exact fun _ X C _ Y P _=>V _ X C _ Y P

end Torus.Pencil.Arbor.Depth.BranchRay.Firth
