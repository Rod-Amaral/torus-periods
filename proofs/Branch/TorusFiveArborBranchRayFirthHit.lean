import TorusFiveArborBranchRayFirthTrade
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


theorem Beam.limit (H:Beam (m+1) d z) (T:Tint 3 (m+1) d z f)
    (R:r≠0) (X:x<3^m) (C:f (put i x)=A):
    Matrix.rays (matrix f m) i A r+3*load m d r (child z i) x≤3^m:=by
  have K:=H.cap (put_lt i X) R
  rw [load_step H.lip] at K
  exact (Nat.add_le_add_right (cross_two T X C r) _).trans K

theorem two_slots (H:Beam 3 d z) (T:Tint 3 3 d z g)
    (X:x<3^2) (C:g (put i x)=A) (I:i≠l) (R:r≠0) (E:B-A=r*(l-i))
    (Y:y<3^2) (W:w<3^2) (U:g (put l y)=B) (V:g (put l w)=B)
    (N:(y:F)≠w) (Z:wt 2 d r ((w:ℤ)-y) (child z l w-child z l y)=0):
    load 2 d r (child z i) x≤1:=by
  have B₁:Reciprocal.Block 3 1 2 (put i) z (child z i):=
    (Reciprocal.Block.same 3 2 (child z i)).prepend H.lip
  let S:Finset ℕ:={put l y,put l w}
  have K:∀u∈S,u<3^(1+(1+1)):=by
    intro u P
    simp only [S,mem_insert,mem_singleton] at P
    rcases P with rfl|rfl
    · exact put_lt _ Y
    exact put_lt _ W
  have D:∀u∈S,Exact 3 0 ((u:ℤ)-put i x) ∧ matchAt 3 d 0 r ((u:ℤ)-put i x) (z u-z (put i x)):=by
    intro u P
    simp only [S,mem_insert,mem_singleton] at P
    rcases P with rfl|rfl
    · exact Sector.aim T Y X U C E I
    exact Sector.aim T W X V C E I
  have Z₁:wt 3 d r ((put l w:ℤ)-put l y) (z (put l w)-z (put l y))=0:=by
    rw [dx,dy H.lip,wt_step,Z,mul_zero]
  have Z₂:wt 3 d r ((put l y:ℤ)-put l w) (z (put l y)-z (put l w))=0:=by
    rw [←neg_sub (put l w:ℤ),←neg_sub (z (put l w)),rev_wt,Z₁]
  have P:=trade (a:=1) H B₁ (by decide) R X K D (by
    intro u U v V N
    simp only [S,mem_insert,mem_singleton] at U V
    rcases U with rfl|rfl <;>rcases V with rfl|rfl <;>first | exact Z₁ | exact Z₂ | simp at N)
  have L:put l y%3^2≠put l w%3^2:=by
    intro L
    have Q:(↑(3:ℕ):ℤ)^2∣(put l w:ℤ)-put l y:=by
      rw [←Int.modEq_iff_dvd,←Nat.cast_pow,Int.natCast_modEq_iff]
      exact L
    rw [dx,pow_succ',mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)≠0),pow_one,
      ←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,Int.cast_natCast] at Q
    exact N Q
  have C₁:Reciprocal.coverage 3 2 S=2:=by
    norm_num at L
    simp [Reciprocal.coverage,S,L]
  norm_num only [Nat.reduceAdd,Nat.reducePow] at P
  omega

theorem slot (H:Beam 3 d z) (T:Tint 3 3 d z g)
    (X:x<3^2) (C:g (put i x)=A) (I:i≠l) (R:r≠0) (E:B-A=r*(l-i))
    (P:∀h:F,matrix (g ∘ put l) 1 h B≤1)
    (L:9<3*(matrix g 2 l B-1)+Matrix.rays (matrix g 2) l B r)
    (V:0<matrix g 2 l B):load 2 d r (child z i) x≤1:=by
  let S:Finset ℕ:=(range (3^2)).filter fun y=>g (put l y)=B
  have K:S.card=matrix g 2 l B:=rfl
  have V₁:0<S.card:=by omega
  obtain ⟨y,Y⟩:=card_pos.mp V₁
  obtain ⟨Y₁,C₁⟩:=mem_filter.mp Y
  have Y₂:y<3^2:=mem_range.mp Y₁
  have U:=H.limit T R Y₂ C₁
  have D:load 2 d r (child z l) y < (S.erase y).card:=by
    rw [card_erase_of_mem Y,K]
    norm_num only [Nat.reducePow] at U;omega
  have Z:∃w∈S.erase y,wt 2 d r ((w:ℤ)-y) (child z l w-child z l y)=0:=by
    by_contra! N
    have B₁:(S.erase y).card≤load 2 d r (child z l) y:=calc
      _ = ∑_∈S.erase y,1:=by simp
      _ ≤ ∑w∈S.erase y,wt 2 d r ((w:ℤ)-y) (child z l w-child z l y):=
        sum_le_sum fun w W=>Nat.pos_of_ne_zero (N w W)
      _ ≤ _:=sum_le_sum_of_subset ((erase_subset y S).trans (filter_subset _ _))
    exact D.not_ge B₁
  obtain ⟨w,W,Z⟩:=Z
  obtain ⟨N,W⟩:=mem_erase.mp W
  obtain ⟨W₁,C₂⟩:=mem_filter.mp W
  have W₂:w<3^2:=mem_range.mp W₁
  apply two_slots H T X C I R E Y₂ W₂ C₁ C₂ _ Z
  obtain ⟨h,u,U₁,rfl⟩:=breakdown Y₂
  obtain ⟨k,v,V₂,rfl⟩:=breakdown W₂
  rw [put_cast,put_cast]
  intro Q
  subst k
  have P₁:=P h
  unfold matrix groupSize at P₁
  have J:u=v:=card_le_one.mp P₁ _ (mem_filter.mpr ⟨mem_range.mpr U₁,C₁⟩)
    _ (mem_filter.mpr ⟨mem_range.mpr V₂,C₂⟩)
  exact N (congrArg _ J.symm)

theorem apart_case (G:Rows a z f L) (H:Beam (a+2) (a+1) z) (T:Tint 3 (a+2) (a+1) z f)
    (O:A≠B) (Q:(L i).win A=3^a) (V:0<(merge L).win B)
    (U:¬Binary (a+1) (f ∘ put i) A B):Apart a f i A B:=by
  obtain ⟨C,Z,Y⟩:=Torus.Pencil.Trio.other O
  have D:=(limits G H T)
  have S:=G.sees O Y.symm Z.symm U
  have E (l:F) (I:i≠l):0<(L l).win B:=D.neighbor I O Y.symm Z.symm Q (by positivity) V S
  refine ⟨O,G.uniform Q,U,?_,?_⟩
  · intro l I
    by_contra R
    obtain ⟨h,K,J⟩:=Torus.Pencil.Trio.other I
    exact closed G H T J.symm I K O Y.symm Z.symm Q (E h J.symm) (G.sees O Y.symm Z.symm R)
  intro l I
  rw [matrix,(G l).model.count]
  exact (G l).above B (E l I)

theorem balanced (P:Apart a f i A B)
    (H:Beam (a+2) d z) (T:Tint 3 (a+2) d z f) (I:i≠l) (J:i≠h) (K:l≠h):
    matrix f (a+1) h B≤matrix f (a+1) l B:=by
  obtain ⟨C,Z,Y⟩:=Torus.Pencil.Trio.other P.diff
  obtain ⟨r,R,E,F₁⟩:=Lens.different3 i l h C A B I.symm J.symm K Y Z.symm P.diff.symm
  have U:0<matrix f (a+1) i C:=tricolor P.diff Y.symm Z.symm P.third
  have V:=H.rays_bound T U R
  rw [rays_ext _ I J K,←E,←F₁,add_sub_cancel,add_sub_cancel] at V
  have D:matrix f (a+1) l A+matrix f (a+1) l B=3^(a+1):=(P.off _ I).total P.diff
  omega

theorem thin (P:Apart a f i A B)
    (H:Beam (a+2) d z) (T:Tint 3 (a+2) d z f)
    (I:i≠l) (R:r≠0) (X:x<3^(a+1)) (C:f (put l x)=B):
    3*load (a+1) d r (child z l) x<matrix f (a+1) l B:=by
  obtain ⟨h,K,J⟩:=Torus.Pencil.Trio.other I
  have M:=H.limit T (i:=l) R X C
  rw [rays_ext _ I.symm K.symm J.symm] at M
  rcases Fern.choices I.symm K.symm J.symm P.diff.symm R with W|⟨Y,Z,W⟩
  · rw [W,P.full,pow_succ'] at M
    have :=P.broad _ I
    omega
  rw [W] at M
  have D:0<matrix f (a+1) i (B+r*(i-l)):=tricolor P.diff Y.symm Z.symm P.third
  have U:matrix f (a+1) h A+matrix f (a+1) h B=3^(a+1):=(P.off _ J.symm).total P.diff
  have :=balanced P H T I J.symm K.symm
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Firth
