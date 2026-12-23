import TorusFiveArborPassageShare
namespace Torus.Pencil.Arbor.Depth.Passage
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

open Torus.Pencil.Arbor.Depth.BranchRay
open Torus.Pencil.Arbor.Depth.BranchRay.Rime
set_option maxHeartbeats 2100000

theorem frame_deviant (H:Frame z f) (Q:OpenTips 3 f) (V:groupSize 3 4 f A=54)
    (D:¬PartialPrefix 3 3 4 (child z i) (f ∘ put i) A):Deviant (child z i) (f ∘ put i) A 11:=by
  obtain ⟨r,R,M⟩:=Ray.visible (by decide) Q H.good H.tint i A
  have E:=H.tint.down H.good.lip i
  exact ⟨H.good.restrict i,E,Q.down i,Q.level V i,⟨r,R,M.screen (agree_digit E A)⟩,D⟩

theorem frame_reach (H:Frame z f) (Q:OpenTips 3 f) (V:groupSize 3 4 f A=54)
    (S:Ray 4 4 z f A r) (R:r≠0)
    (P:PartialPrefix 3 3 4 (child z i) (f ∘ put i) A)
    (X:x<3^3) (C:f (put i x)=A):32≤
      rays (Orchard.bins 3 f (tint 3 4 z) A) i (tint 3 4 z (put i x)) 0:=by
  have L (l:F):∃B:F,16≤stripe 3 f (tint 3 4 z) A l B:=by
    by_cases U:PartialPrefix 3 3 4 (child z l) (f ∘ put l) A
    · have M:matrix f 3 l A=18:=Q.level V l
      obtain ⟨B,W⟩:=stripe_whole H.good.lip U (by omega)
      exact ⟨B,by omega⟩
    exact (common_chunk (frame_deviant H Q V U)).stripe H.good.lip (by decide)
  choose φ M using L
  have K:=agree_digit H.tint A
  have E:=unite (S.screen K) R H.good K φ (fun i=>by have:=M i;omega)
    (fun i l _=>by have:=M i;have:=M l;omega)
  obtain ⟨u,Y,D,N⟩:=stripe_point (lt_of_lt_of_le (by decide:0<16) (M i))
  have U₁:φ i=tint 3 4 z (put i x):=N.symm.trans (pin H.good.lip K P X C _ Y D)
  rw [←U₁,Matrix.rays,add_zero,sub_zero,←as_bin,←as_bin]
  have V₁:=M (i+1);have V₂:=M (i-1)
  rw [←E i (i+1)] at V₁
  rw [←E i (i-1)] at V₂
  exact Nat.add_le_add V₁ V₂

theorem frame_finish (H:Frame z f) (Q:OpenTips 3 f) (V:groupSize 3 4 f A=54)
    (J:∀x<3^4,f x=A→135≤need 4 3 4 z x→(Flow.toll 3 4 z x 4 1+Flow.toll 3 4 z x 4 2=36 ∨
      (5≤Flow.toll 3 4 z x 4 1 ∧ Flow.toll 3 4 z x 4 1≤18 ∧
       5≤Flow.toll 3 4 z x 4 2 ∧ Flow.toll 3 4 z x 4 2≤18)))
    (S:Ray 4 4 z f A r) (R:r≠0)
    (P:PartialPrefix 3 3 4 (child z i) (f ∘ put i) A)
    (Z:Narrow (child z i) (f ∘ put i) A):False:=by
  obtain ⟨e,O,W⟩:=Ray.visible (by decide) Q H.good H.tint i A
  obtain ⟨h,G⟩:=lift (Q.down i) (H.good.restrict i) (H.tint.down H.good.lip i)
    (Q.level V i) P Z W O
  exact pinch H Q V J ((S.down H.good.lip i).screen P) R P G (fun _=>frame_reach H Q V S R P)

theorem frame_scattered (H:Frame z f) (Q:OpenTips 3 f) (V:groupSize 3 4 f A=54)
    (G:∀i:F,Deviant (child z i) (f ∘ put i) A 11):False:=by
  let i:F:=0
  let l:F:=1
  let h:F:=2
  have I:i≠l:=by decide
  have J:i≠h:=by decide
  have K:l≠h:=by decide
  have U (r:F) (R:r≠0) (x:ℕ) (X:x<3^3) (C:f (put i x)=A):load 3 3 r (child z i) x≤5:=by
    let B:=A+r*(l-i)
    have O:A≠B:=by simp [B,R,sub_ne_zero.mpr I.symm]
    have Y:A≠B+r*(h-l):=by
      have E:B+r*(h-l)=A+r*(h-i):=by unfold B;ring
      rw [E];simp [R,sub_ne_zero.mpr J.symm]
    apply four (B:=B) H.good H.tint I R (by unfold B;ring) (G l) O _ X C
    intro w W D
    have M:=Peak.limit H.good H.tint R W D
    rw [rays_ext _ I.symm K J,show B+r*(i-l)=A by unfold B;ring,Q.level V i] at M
    have N:4≤matrix f 3 h (B+r*(h-l)):=(G h).minority Y
    simp only [Nat.reducePow,Nat.reduceMul] at M
    omega
  obtain ⟨a,b,c,B,_,_,_,_,E,_⟩:=common (G i)
  have L (x:ℕ) (X:x<3^3) (C:f (put i x)=A):tint 3 3 (child z i) x=B:=by
    obtain ⟨j,u,Y,rfl⟩:=breakdown X
    by_cases D:j=b
    · subst j
      exact stripe_eq (E.trans (((G i).openTips.level (G i).full b).symm)) Y C
    by_contra D₀
    let r:=(B-tint 3 3 (child z i) (put j u))/(b-j)
    have R:r≠0:=div_ne_zero (sub_ne_zero.mpr (Ne.symm D₀)) (sub_ne_zero.mpr (Ne.symm D))
    have Z:tint 3 3 (child z i) (put j u)+r*(b-j)=B:=by
      unfold r
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm D)),add_sub_cancel]
    obtain ⟨e,O,S⟩:=Torus.Pencil.Trio.other D
    have W:=stripe_load (G i).color (i:=j) (A:=A) Y C rfl r
    rw [rays_ext _ D S.symm O.symm,Z,E] at W
    have :=U r R _ X C
    simp only [Nat.reduceAdd] at W
    omega
  apply (G i).different
  intro x X C y Y D
  exact equal_tint (agree_digit (G i).color A _ X C _ Y D) ((L _ Y D).trans (L _ X C).symm)

theorem frame_aligned (H:Frame z f) (Q:OpenTips 3 f) (V:groupSize 3 4 f A=54):
    ∃i:F,PartialPrefix 3 3 4 (child z i) (f ∘ put i) A ∧ Narrow (child z i) (f ∘ put i) A:=by
  have D (i l h B:F) (I:i≠l) (J:i≠h) (K:l≠h) (Y:B≠A)
      (P:0<matrix f 3 l B) (M:0<matrix f 3 h B):
      Narrow (child z i) (f ∘ put i) A:=by
    intro r R x X C
    have :=matched_load H.good H.tint I J K Y P M R X C
    norm_num only [Nat.reducePow] at this
    omega
  by_cases W:∀i:F,PartialPrefix 3 3 4 (child z i) (f ∘ put i) A
  · obtain ⟨i,l,h,B,I,J,K,Y,P,M⟩:=Rime.repeated Q V
    exact ⟨i,W i,D i l h B I J K Y P M⟩
  push Not at W
  obtain ⟨l,L⟩:=W
  have E:∃i:F,PartialPrefix 3 3 4 (child z i) (f ∘ put i) A:=by
    by_contra! N
    exact frame_scattered H Q V (fun i=>frame_deviant H Q V (N i))
  obtain ⟨i,Y⟩:=E
  have I:i≠l:=by rintro rfl;exact L Y
  obtain ⟨h,K,J⟩:=Torus.Pencil.Trio.other I
  have Z (B:F) (O:B≠A) (M:0<matrix f 3 h B):Narrow (child z i) (f ∘ put i) A:=
    D i l h B I J.symm K.symm O (lt_of_lt_of_le (by decide:0<4) ((frame_deviant H Q V L).minority O.symm)) M
  refine ⟨i,Y,?_⟩
  rcases minority Q V h with M|M
  · exact Z (A+1) (by simp) M
  exact Z (A-1) (by simp) M

end Torus.Pencil.Arbor.Depth.Passage
