import TorusFiveArborBranchRayFrostSix
namespace Torus.Pencil.Arbor.Depth.BranchRay.Frost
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


theorem ties (Q:OpenTips 2 f) (W:5≤matrix f 2 l A) (V:4≤matrix f 2 i A):
    Links 1 f A i l:=by
  have E:∃h:F,2≤weight 1 f A i h:=by
    obtain ⟨h,_,U⟩:=highest (f ∘ put i) A 1
    unfold matrix at V U
    unfold weight
    norm_num only [Nat.reduceAdd] at U
    exact ⟨h,by omega⟩
  have Y:∃o e:F,e≠o ∧ 2≤weight 1 f A l o ∧ 2≤weight 1 f A l e:=by
    have B (j:F):weight 1 f A l j≤2:=((Q.down l).down j).bound A
    have K:5≤weight 1 f A l 0+weight 1 f A l 1+weight 1 f A l 2:=by
      unfold matrix at W
      rw [sizes,sum3] at W
      exact W
    by_contra! R
    have :=B 0;have :=B 1;have :=B 2
    have :=R 0 1 (by decide)
    have :=R 0 2 (by decide)
    have :=R 1 2 (by decide)
    omega
  obtain ⟨h,U⟩:=E
  obtain ⟨o,e,N,J,K⟩:=Y
  exact ⟨h,o,e,N,by omega,by omega,by omega,by norm_num;omega,by norm_num;omega⟩

theorem peak_twentyseven (Q:OpenTips 2 f) (H:Feasible 3 3 11 z) (T:Tint 3 3 2 z f)
    (G:Wind 2 6 z f A) (Y:Rich 3 2 6 z f A) (O:A≠B) (J:A≠C) (Z:B≠C)
    (D:Quorum.Model 2 f D₀) (E:D₀.win C=0) (U:14≤groupSize 3 3 f A):
    Spire.Pressure 3 6 29 z f A:=by
  by_cases K:∃i:F,matrix f 2 i A=6
  · obtain ⟨i,V⟩:=K
    exact peak_price Q H (full_prefix Q H T G V) (full_gain Q H T G (by decide) V)
      (by omega:5≤matrix f 2 i A) U
  have V (i:F):4≤matrix f 2 i A ∧ matrix f 2 i A≤5:=by
    have K₁ (l:F):matrix f 2 l A≤5:=by
      have :=(Q.down l).bound A
      have P:matrix f 2 l A≠6:=fun E=>K ⟨l,E⟩
      unfold matrix at *
      norm_num only [Nat.reducePow,Nat.reduceAdd,Nat.reduceMul] at *
      omega
    rw [row_sum (i:=i) 2 f A zero_ne_one] at U
    have :=K₁ i;have :=K₁ (i+1);have :=K₁ (i-1)
    unfold matrix at *
    omega
  obtain ⟨L,M⟩:=Fern.nine.rows H T Q
  rw [win_model M H T D] at E
  have F₁ (l:F):4*3^(1+1)≤9*matrix f (1+1) l B:=by
    have P:=local9 (M l) O J Z (absent_row E l)
    have R:=V l
    unfold Local at P
    unfold matrix at *
    norm_num only [Nat.reducePow,Nat.reduceAdd,Nat.reduceMul] at *
    omega
  have K₁ (i:F):Gain 2 6 (child z i) (f ∘ put i) A:=
    (G.down H T O F₁ i).nine (Lip.sub H.lip i) (T.down H.lip i) (by decide) (V i).1
  obtain ⟨l,_,R⟩:=highest f A 2
  norm_num only [Nat.reduceAdd] at R
  have W:5≤matrix f 2 l A:=by omega
  have W₁:0<groupSize 3 2 (f ∘ put l) A:=lt_of_lt_of_le (by decide:0<5) W
  obtain ⟨x,X⟩:=card_pos.mp W₁
  obtain ⟨X,P⟩:=mem_filter.mp X
  have Z₁:=stitch Y H.lip T (fun i=>(K₁ i).share)
    (l:=l) (fun i _=>.inl (ties Q W (V i).1)) (mem_range.mp X) P (by decide)
  exact peak_price Q H Z₁ (K₁ l) W U

end Torus.Pencil.Arbor.Depth.BranchRay.Frost
