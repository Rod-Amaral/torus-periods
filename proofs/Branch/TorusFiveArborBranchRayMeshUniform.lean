import TorusFiveArborBranchRayMeshSix
namespace Torus.Pencil.Arbor.Depth.BranchRay.Mesh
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
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Groups
variable {I J L P R₀ S U₀ V W Y:ZMod 3}
open Torus.Chain.Canopy.Last
variable {u₀ v₀ c₀ t₀ b₀ p₀:ℤ}
variable {E₀:F→F}
variable {I₀ J₀ L₀:ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {v₁:ℕ→ℤ}
variable {α β κ ι:F}
open Torus.Pencil.Arbor.Depth.BranchRay.Apex
variable {M:F→F→ℕ} {a₁ a₂ b₁ b₂:F→F}
variable {ρ I₁ L₁ α₁:ZMod p} {φ:ℕ→ZMod p}
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
variable {r' h₀ h₁ h₂ k₀ k₁ k₂ g₀ g₁ g₂ : F}
open Torus.Pencil.Arbor.Depth.BranchRay.Tile
variable {L₁' T₁ T₂ T₃ : F}

theorem impossible (H:Feasible 3 2 (n+1) z) (T:Tint 3 2 1 z f)
    (Q:groupSize 3 2 f A=6) (L:∀u:F,(pieces z f A u).card=2)
    (M:Binary 2 f A B) (N:A≠B):False:=by
  have P:=all_two H T Q L
  have D:=quiet_two H T M N (fun i=>(P i).le)
  have Z (i:F):∃x<3^1,f (put i x)=A:=by
    obtain ⟨u,U⟩:=card_pos.mp (lt_of_lt_of_le (by decide:0<2) (P i).ge)
    exact ⟨u,mem_range.mp (mem_filter.mp U).1,(mem_filter.mp U).2⟩
  choose v V C using Z
  let t:F→F:=fun j=>tint 3 2 z (put j (v j))
  have U (i:F):put i (v i)∈segment f A i:=
    mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_range.mpr (V i),C i⟩,rfl⟩
  have E (i:F):pieces z f A (t i)=segment f A i:=
    (eq_of_subset_of_card_le (segment_color H.lip (D i) (U i))
      (by rw [L,segment_size,P])).symm
  have K:Function.Injective t:=by
    intro i j W
    have X:=U i
    rw [←E i,W,E j] at X
    exact (put_cast _ _).symm.trans (segment_in X).2.2
  obtain ⟨r,R,F₁,F₂⟩:=(show ∀a b c:F,a≠b → a≠c → b≠c →
      ∃r:F,r≠0 ∧ b-a=r*(1-0) ∧ c-a=r*(2-0) by decide) (t 0) (t 1) (t 2)
        (K.ne (by decide)) (K.ne (by decide)) (K.ne (by decide))
  have B₁ (i:F) (J:i≠0) (W:t i-t 0=r*(i-0)):2≤mass 3 1 2 z 0 (v 0) r i:=by
    apply (P i).ge.trans
    apply mass_at J (V i) (C i) (D i) _ H.lip
    apply tint_match (d:=2) (j:=0)
      ((T.diff (put_lt 0 (V 0)) (put_lt i (V i))).mp ((C 0).trans (C i).symm))
      (by rw [pow_zero,one_mul])
    simpa only [zero_add,Int.cast_sub,Int.cast_natCast,put_cast,t] using W
  have A₁:=Nat.add_le_add (B₁ 1 (by decide) F₁) (B₁ 2 (by decide) F₂)
  rw [←sum_pair (by decide:(1:F)≠2)] at A₁
  have B₂:2+2≤cross 1 2 r z 0 (v 0):=A₁.trans (sum_le_sum_of_subset (subset_univ _))
  have K₁:=load_any (d:=2) H.free (put_lt 0 (V 0)) R
  rw [load_step H.lip] at K₁
  exact (by decide:¬2+2≤3^1) (B₂.trans ((Nat.le_add_right _ _).trans K₁))

theorem isolated (G:Clan z f A B i l x) (N:h≠i):∃y<3^3,f (put h y)=B:=by
  by_contra! L
  have H:Solid 3 3 (f ∘ put h) A:=fun y U=>
    (G.node.binary _ (put_lt h U)).resolve_right (L _ U)
  have V:h≠l:=by intro W;subst h;exact L _ G.ext G.opp
  have G':Clan z f A B h l x:=⟨G.node,H,V.symm,G.ext,G.opp,G.budget⟩
  obtain ⟨e,Q,P⟩:=unusual G G' N
  have M:=weak_node G.node l
  have U (u:F):pieces (child (child z l) e) ((f ∘ put l) ∘ put e) A u=
      bunch (child z l) (f ∘ put l) A e u:=by
    simp only [pieces,bunch,Function.comp_apply,tint_child,Nat.reduceAdd]
  exact impossible (M.good.restrict e) (M.tint.down M.good.lip e) Q
    (fun u=>by rw [U];exact P u) (M.binary.down e) M.ne

theorem uniform (G:Clan z f A B i l x):uniform54 (matrix (Matrix.next z i) 2):=by
  let r:=(A-B)/(i-l)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr G.node.ne) (sub_ne_zero.mpr G.ne.symm)
  have E:A-B=r*(i-l):=(div_mul_cancel₀ _ (sub_ne_zero.mpr G.ne.symm)).symm
  obtain ⟨h,H,L⟩:=(show ∀u v:F,∃h:F,h≠u ∧ h≠v by decide) i l
  obtain ⟨y,Y,C⟩:=isolated G H
  rcases three_cases G R E with ⟨P,_⟩|⟨P,_⟩|⟨P,_⟩
  · exact P
  · exact (G.node.ne ((only_one G P H L _ Y).symm.trans C)).elim
  exact (G.node.ne ((only_one G P H L _ Y).symm.trans C)).elim
end Torus.Pencil.Arbor.Depth.BranchRay.Mesh
