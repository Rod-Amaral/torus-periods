import TorusFiveArborBranchRayFirthHit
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
variable {σ:ℕ→ℕ} {Z:ℕ→ℤ}


theorem Plane.six (G:Plane k 1 n z f)
    (V:groupSize 3 2 f A=6) (R:r≠0)
    (D:∀x<3^2,f x=A → load 2 2 r z x<2 ∧ load 2 2 (-r) z x≤2):
    PartialPrefix 3 2 3 z f A:=by
  obtain ⟨i,X,P⟩:=G.busy (by omega:4≤groupSize 3 2 f A)
  apply Zebra.gather G.good.lip G.low P (by omega) (fun j=>le_of_eq ((G.tips.level V j).trans X.symm)) R
  intro x W C
  have :=D x W C
  change 3*load 2 2 r z x<groupSize 3 2 f A ∧ 3*load 2 2 (-r) z x≤groupSize 3 2 f A
  omega

theorem Plane.first9 (G:Plane k 2 n z f)
    (V:groupSize 3 3 f A=18):
    ∃i:F,PartialPrefix 3 2 3 (child z i) (f ∘ put i) A:=by
  obtain ⟨i,l,h,B,I,J,K,Y,P,W⟩:=G.tips.matched V
  let r:=(B-A)/(l-i)
  have E:B-A=r*(l-i):=(div_mul_cancel₀ _ (sub_ne_zero.mpr I.symm)).symm
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr Y) (sub_ne_zero.mpr I.symm)
  have Z:9<3*(matrix f 2 l B-1)+Matrix.rays (matrix f 2) l B r:=by
    rw [rays_ext _ I.symm K J,show B+r*(i-l)=A by linear_combination E,
      show B+r*(h-l)=A-(B-A) by
        rw [(show ∀i l h:F,i≠l → i≠h → l≠h → h-l=l-i by decide) _ _ _ I J K,←E]
        exact (show ∀A B:F,B+(B-A)=A-(B-A) by decide) _ _]
    have V₁:matrix f 2 i A=6:=G.tips.level V i
    have V₂:matrix f 2 h A=6:=G.tips.level V h
    have U:=Peak.three_labels (f ∘ put h) 2 A (sub_ne_zero.mpr Y)
    rw [add_sub_cancel] at U
    norm_num only [Nat.reducePow] at U
    unfold matrix at *
    omega
  have K₁:=G.good.high_odd (by decide)
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  have H:=G.beam (d:=2) (by decide)
  refine ⟨i,(G.down i).six (G.tips.level V i) R ?_⟩
  intro x X C
  have N:=slot H G.low X C I R E (G.tips.spots V l Y) Z (by omega)
  have M:=H.limit G.low (i:=i) (neg_ne_zero.mpr R) X C
  rw [rays_ext _ J I K.symm,
    show A+-r*(h-i)=B by
      rw [(show ∀i l h:F,i≠l → i≠h → l≠h → h-i=-(l-i) by decide) _ _ _ I J K,neg_mul_neg,←E]
      ring] at M
  norm_num only [Nat.reducePow] at M
  omega

theorem Plane.eighteen (G:Plane k 2 n z f)
    (V:groupSize 3 3 f A=18)
    (D:∀r:F,r≠0 → ∀x<3^3,f x=A → load 3 3 r z x<6):
    PartialPrefix 3 3 4 z f A:=by
  obtain ⟨i,P⟩:=G.first9 V
  have E:groupSize 3 2 (f ∘ put i) A=6:=G.tips.level V i
  apply Peak.gather G.good.lip (agree_digit G.low A) P (by omega)
  rw [E];exact D

theorem Plane.opposite (G:Plane k 2 n z f)
    (V:Binary 3 f A B) (O:A≠B) (J:4≤matrix f 2 i B)
    (R:r≠0) (X:x<3^2) (C:f (put i x)=B):load 2 2 r (child z i) x<2:=by
  let l:=i+(A-B)/r
  have I:i≠l:=Ne.symm (by simp [l,div_ne_zero (sub_ne_zero.mpr O) R])
  have E:A-B=r*(l-i):=by
    rw [show l-i=(A-B)/r from add_sub_cancel_left _ _,mul_div_cancel₀ _ R]
  obtain ⟨h,K,L⟩:=Torus.Pencil.Trio.other I
  have D:matrix f 2 l A+matrix f 2 l B=9:=(V.down l).total O
  have P:matrix f 2 l B≤6:=(G.tips.down l).bound _
  by_cases Z:4≤matrix f 2 l A
  · have U:=(G.beam (d:=2) (by decide)).limit G.low (i:=i) R X C
    rw [rays_ext _ I L.symm K.symm,←E,add_sub_cancel] at U
    norm_num only [Nat.reducePow] at U
    omega
  have W:matrix f 2 l B=6:=by omega
  apply Nat.lt_of_le_of_lt (slot (G.beam (d:=2) (by decide)) G.low X C I R E _ _ (by omega)) (by decide)
  · intro j
    have X₁:matrix (f ∘ put l) 1 j B=2:=(G.tips.down l).level W j
    have X₂:matrix (f ∘ put l) 1 j A+matrix (f ∘ put l) 1 j B=3:=
      ((V.down l).down j).total O
    omega
  rw [rays_ext _ I.symm K.symm L.symm,show A+r*(i-l)=B by linear_combination E]
  omega

theorem Plane.leader (G:Plane k 2 n z f)
    (V:Binary 3 f A B) (O:A≠B) (J:4≤matrix f 2 i B):
    PartialPrefix 3 2 3 (child z i) (f ∘ put i) B:=by
  have K:=G.good.high_odd (by decide)
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  apply (G.down i).gather J
  exact fun _ R _ X C=>G.opposite V O J R X C

theorem Plane.across (G:Plane k 2 n z f)
    (V:Binary 3 f A B) (O:A≠B) (J:9<groupSize 3 3 f B)
    (D:∀r:F,r≠0 → ∀x<3^3,f x=B → 3*load 3 3 r z x<groupSize 3 3 f B):
    PartialPrefix 3 3 4 z f B:=by
  obtain ⟨i,P⟩:∃i:F,groupSize 3 3 f B≤3*matrix f 2 i B:=by
    rw [matrix_sum f 2,sumcol]
    by_contra! R
    have :=R 0;have :=R 1;have :=R 2
    omega
  have W:=G.leader V O (by omega:4≤matrix f 2 i B)
  unfold matrix at P
  apply Peak.gather G.good.lip (agree_digit G.low B) W (by omega)
  intro r R x X C
  have :=D r R x X C
  change load 3 3 r z x<groupSize 3 2 (f ∘ put i) B
  omega

theorem relay (H:Beam (a+3) d z) (T:Tint 3 (a+3) d z f)
    (I:i≠l) (R:r≠0) (E:B-A=r*(l-i))
    (W:Covers (a+1) (f ∘ put l) B)
    (Y:PartialPrefix 3 (a+2) (d+1) (child z l) (f ∘ put l) B)
    (L:Reciprocal.Block 3 a 2 σ (child z i) Z)
    (X:x<3^2) (C:f (put i (σ x))=A):load 2 d r Z x=0:=by
  choose v V D using W
  let ψ:=fun h:F=>put l (put h (v h))
  let S:=univ.image ψ
  have K:∀u∈S,u<3^(a+1+(1+1)):=by
    intro u U
    obtain ⟨h,_,rfl⟩:=mem_image.mp U
    exact put_lt _ (put_lt _ (V _))
  have M:∀u∈S,Exact 3 0 ((u:ℤ)-put i (σ x)) ∧ matchAt 3 d 0 r ((u:ℤ)-put i (σ x)) (z u-z (put i (σ x))):=by
    intro u U
    obtain ⟨h,_,rfl⟩:=mem_image.mp U
    exact Sector.aim T (put_lt h (V _)) (L.bound _ X) (D _) C E I
  have U:=trade (a:=1) H (L.prepend H.lip) (by omega) R X K M (by
    intro u U w W₁ N
    obtain ⟨h,_,rfl⟩:=mem_image.mp U
    obtain ⟨o,_,rfl⟩:=mem_image.mp W₁
    unfold ψ at N ⊢
    rw [dx,dy H.lip,wt_step,quiet_edge _ R (fun P=>N (by rw [dx,pow_succ'];exact mul_dvd_mul_left _ P))
      (Y _ (put_lt h (V h)) (D h) _ (put_lt o (V o)) (D o)),mul_zero])
  have J:Reciprocal.coverage 3 2 S=3:=by
    rw [Reciprocal.coverage,show S=univ.image ψ from rfl,image_image,card_image_of_injOn]
    · simp [ZMod.card]
    intro h _ o _ P
    have B₁:(↑(3:ℕ):ℤ)^2∣(ψ o:ℤ)-ψ h:=by
      rw [←Int.modEq_iff_dvd,←Nat.cast_pow,Int.natCast_modEq_iff]
      exact P
    have B₂:(↑(3:ℕ):ℤ)^1∣(put o (v o):ℤ)-put h (v h):=one_less (i:=l) B₁
    rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,Int.cast_natCast,
      put_cast,put_cast] at B₂
    exact B₂
  norm_num only [Nat.reducePow,Nat.reduceAdd] at U
  omega

theorem relay_apart (P:Apart (a+1) f i A B)
    (H:Beam (a+3) d z) (T:Tint 3 (a+3) d z f) (Q:OpenTips (a+2) f)
    (V:∀l:F,i≠l → PartialPrefix 3 (a+2) (d+1) (child z l) (f ∘ put l) B)
    {σ:ℕ→ℕ} {Z:ℕ→ℤ} (L:Reciprocal.Block 3 a 2 σ (child z i) Z)
    (R:r≠0) (X:x<3^2) (C:f (put i (σ x))=A):load 2 d r Z x=0:=by
  let l:=i+(B-A)/r
  have I:i≠l:=Ne.symm (by simp [l,div_ne_zero (sub_ne_zero.mpr P.diff.symm) R])
  have E:B-A=r*(l-i):=by
    rw [show l-i=(B-A)/r from add_sub_cancel_left _ _,mul_div_cancel₀ _ R]
  exact Firth.relay H T I R E ((Q.down l).covers (P.off _ I)) (V _ I) L X C
end Torus.Pencil.Arbor.Depth.BranchRay.Firth
