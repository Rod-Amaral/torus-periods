import TorusFiveArborBranchRayHavenOne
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

theorem reduced (P:Harbor.Panel z f A B C):
    234≤groupSize 3 5 f A ∧ ∃i:F,∀l:F,i≠l→Solid 3 4 (f ∘ put l) A:=by
  by_cases W:∃i:F,0<matrix f 4 i B
  · obtain ⟨i,V⟩:=W
    have Q (l:F) (I:i≠l):matrix f 4 l A=81:=by
      have :=P.sum l
      have D:¬0<matrix f 4 l B:=one P I V
      omega
    refine ⟨?_,i,fun l I=>Groups.enough (Q _ I).ge⟩
    obtain ⟨l,h,I,J,K⟩:∃l h:F,i≠l ∧ i≠h ∧ l≠h:=
      ⟨i+1,i-1,(show ∀i:F,i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1 by decide) i⟩
    rw [sum_total _ _ _ I J K,Q _ I,Q _ J]
    have :=mass P i
    omega
  push Not at W
  have E (l:F):matrix f 4 l A=81:=by
    have :=P.sum l
    have :=W l
    omega
  refine ⟨?_,0,fun l _=>Groups.enough (E _).ge⟩
  rw [matrix_sum,sumcol,E,E,E]
  decide

theorem peer (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (S:Solid 3 5 (f ∘ put i) A) (N:¬Passage.Vary z f i A) (I:i≠l):
    ∃B C:F,Harbor.Panel (child z l) (f ∘ put l) A B C:=by
  have F₀ (h:F) (J:i≠h):¬Solid 3 5 (f ∘ put h) A:=fun W=>N (Passage.varies H T J.symm W)
  have Z:=F₀ _ I
  unfold Solid at Z
  push Not at Z
  obtain ⟨x,X,D⟩:=Z
  let B:=f (put l x)
  have U:A≠B:=Ne.symm D
  have R:0<matrix f 5 l B:=Wave.present_iff.mp ⟨x,X,rfl⟩
  obtain ⟨h,J,K⟩:=Torus.Pencil.Trio.other I
  obtain ⟨C,V,Y⟩:=Torus.Pencil.Trio.other U
  have E:matrix f 5 l C=0:=by
    by_contra! W
    have :=(Grotto.peer H T S I K.symm J.symm U Y.symm V.symm R).1
    have :=(Grotto.peer H T S I K.symm J.symm Y.symm U V (Nat.pos_of_ne_zero W)).1
    have :=Ferry.total f 5 h U Y.symm V.symm
    exact F₀ h K.symm (Groups.enough (show 3^5≤matrix f 5 h A by omega))
  have F₁ (u:F):matrix (f ∘ put l) 4 u C=0:=by
    by_contra! M
    obtain ⟨x,X,Q⟩:=Wave.present_iff.mpr (Nat.pos_of_ne_zero M)
    have :0<matrix f 5 l C:=Wave.present_iff.mp ⟨_,put_lt u X,Q⟩
    omega
  refine ⟨B,C,(Forge.top H T).down l,?_,U,Y.symm,V.symm,F₁,Grotto.solid27 H T S I⟩
  unfold Passage.Vary at N
  push Not at N
  obtain ⟨w,W⟩:=N
  intro x X C y Y D
  have Q:=dvd_sub (W l I.symm y Y D) (W l I.symm x X C)
  rw [sub_sub_sub_cancel_right,dy H.lip,show 6=5+1 by decide,pow_succ'] at Q
  exact (mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)≠0)).mp Q

theorem mass711 (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (S:Solid 3 5 (f ∘ put i) A) (N:¬Passage.Vary z f i A):
    711≤groupSize 3 6 f A:=by
  have V (l:F) (I:i≠l):234≤matrix f 5 l A:=by
    obtain ⟨B,C,P⟩:=peer H T S N I
    exact (reduced P).1
  obtain ⟨l,h,I,J,K⟩:∃l h:F,i≠l ∧ i≠h ∧ l≠h:=
    ⟨i+1,i-1,(show ∀i:F,i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1 by decide) i⟩
  have :=V l I
  have :=V h J
  have Z:matrix f 5 i A=243:=full_size S
  rw [sum_total _ _ _ I J K]
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Haven
