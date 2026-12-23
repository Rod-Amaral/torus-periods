import TorusFiveArborBranchRayFernEcho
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
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
open Torus.Pencil.Arbor.Depth.BranchRay.Zebra
variable {M₁:F→F→ℕ}
open Torus.Chain.Canopy.Last


theorem highest (f:ℕ→F) (A:F) (m:ℕ):
    ∃i:F,(∀l:F,matrix f m l A≤matrix f m i A) ∧ groupSize 3 (m+1) f A≤3*matrix f m i A:=by
  obtain ⟨i,_,V⟩:=exists_max_image univ (fun i:F=>matrix f m i A) univ_nonempty
  have P (l:F):matrix f m l A≤matrix f m i A:=V l (mem_univ _)
  refine ⟨i,P,?_⟩
  rw [matrix_sum f m,sumcol]
  have :=P 0;have :=P 1;have :=P 2
  omega

theorem facing (H:Feasible 3 (m+1) n z) (T:Tint 3 (m+1) d z f) (V:Binary (m+1) f A B)
    (O:A≠B) (I:i≠l) (J:i≠h) (K:l≠h):
    ∃r:F,r≠0 ∧ ∀x<3^m,f (put i x)=B →
      3*load m d r (child z i) x≤matrix f m l B ∧
      3*load m d (-r) (child z i) x≤matrix f m h B:=by
  let r:=(A-B)/(l-i)
  have E:A-B=r*(l-i):=(div_mul_cancel₀ _ (sub_ne_zero.mpr I.symm)).symm
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr O) (sub_ne_zero.mpr I.symm)
  refine ⟨r,R,fun x X C=>?_⟩
  have P:=Peak.limit H T (i:=i) R X C
  have U:=Peak.limit H T (i:=i) (neg_ne_zero.mpr R) X C
  rw [rays_ext _ I J K,←E,add_sub_cancel] at P
  rw [rays_ext _ J I K.symm,
    (show ∀i l h:F,i≠l → i≠h → l≠h → h-i=-(l-i) by decide) _ _ _ I J K,
    neg_mul_neg,←E,add_sub_cancel] at U
  have D:matrix f m l A+matrix f m l B=3^m:=(V.down l).total O
  have F₁:matrix f m h A+matrix f m h B=3^m:=(V.down h).total O
  omega

theorem OpenTips.high (Q:OpenTips 3 f) (H:Feasible 3 4 n z) (T:Tint 3 4 (d+3) z f)
    (V:Binary 4 f A B) (O:A≠B)
    (D:9<matrix f 3 i B) (I:matrix f 3 l B<matrix f 3 i B)
    (E:∀j:F,matrix f 3 j B≤matrix f 3 i B):
    PartialPrefix 3 3 (d+4) (child z i) (f ∘ put i) B:=by
  have J:i≠l:=by rintro rfl;omega
  obtain ⟨h,K,L⟩:=Torus.Pencil.Trio.other J
  obtain ⟨r,R,M⟩:=facing H T V O J L.symm K.symm
  have K₁:=H.high_odd (by decide)
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  obtain ⟨j,F₁,U⟩:=highest (f ∘ put i) B 2
  have W:4≤matrix (f ∘ put i) 2 j B:=by unfold matrix at D;norm_num at U;omega
  have P:=(Q.down i).leader (H.restrict i) (T.down H.lip i) (V.down i) O W
  apply Zebra.gather (H.restrict i).lip (T.down H.lip i) P (by omega) F₁ R
  intro x X C
  exact ⟨lt_of_le_of_lt (M x X C).1 I,(M x X C).2.trans (E h)⟩

end Torus.Pencil.Arbor.Depth.BranchRay.Fern
