import TorusFiveArborBranchRayApexSurface
namespace Torus.Pencil.Arbor.Depth.BranchRay.Apex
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

theorem silent_nine (H:Feasible 3 2 9 z) (S:Silent 3 1 5 z):False:=by
  have E:Solid 3 2 (fun _:ℕ=>(0:F)) 0:=fun _ _=>rfl
  have G:Gain 2 5 z (fun _:ℕ=>(0:F)) 0:=by
    refine ⟨?_,fun i=>⟨?_,fun _=>trivial⟩⟩
    · exact fun x X _ y Y _=>S.decide_more (by decide) H 0 x X y Y (by simp)
    exact fun x X _ y Y _=>(S.down H.lip i).decide_more (by decide) (H.restrict i) 0 x X y Y
      (by simp)
  obtain ⟨x,X,_,P⟩:=Reserve.start (k:=1) (b:=1) H G E
  have K:=Reserve.upper H (b:=1) (D:=5) rfl X
  norm_num [penalty] at P K
  omega

theorem unequal (G:Surface z ι) (D:Shape z i U₀ V E₀):U₀≠V:=by
  intro F₁
  subst V
  have H:=G.good.restrict i
  have T:=g_tint G i
  have K:Solid 3 2 (tint 3 3 z ∘ put i) U₀:=by
    intro y Y
    obtain ⟨j,w,W,rfl⟩:=breakdown Y
    have L:=D.value j (w:F)
    simpa [dot,pos,ZMod.val_natCast,Nat.mod_eq_of_lt (by simpa using W:w<3)] using L
  have P:Prefix 3 2 3 (child z i):=
    fun x X y Y=>(T.diff X Y).mp ((K _ X).trans (K _ Y).symm)
  have Z:Quiet 3 2 (child z i):=quiet_prefix H.lip
    (fun x X y Y=>(pow_dvd_pow _ (by decide:2≤3)).trans (P _ X _ Y))
  apply silent_nine H
  apply spareChain H
  intro d U
  rcases (show d=0 ∨ d=1 ∨ 1<d by omega) with rfl|rfl|L
  · refine ⟨1,one_ne_zero,fun x X=>?_⟩
    rw [Z x X _ (mem_units.mpr one_ne_zero)];decide
  · refine ⟨1,one_ne_zero,fun x X=>?_⟩
    rw [quiet_one H P _ X];decide
  exact G.room _ L U i

theorem blocked (G:Surface z ι)
    (D:Shape z i U₀ V E₀) (N:U₀≠V) (F₁:dot z i h o=U₀) (R:r≠0):
    load 1 2 r (child (child z i) h) o.val=0:=by
  have K:∀u v r:F,u≠v → r≠0→1≤count u v (u+r)+count u v (u-r):=by decide
  have H:=G.good.restrict i
  have L:=cross_two (g_tint G i) (i:=h) (ZMod.val_lt o) F₁ r
  have W:=load_any (d:=2) H.free (put_lt h (ZMod.val_lt o)) R
  rw [load_step H.lip] at W
  rw [D.size,D.size] at L
  have :=K _ _ _ N R
  norm_num at W
  omega

theorem dim (G:Surface z ι)
    (D:Shape z i U₀ V E₀) (N:U₀≠V) (F₁:dot z i h o=U₀) (F₂:dot z i h e=U₀):
    (3:ℤ)^5∣z (pos i h e)-z (pos i h o):=by
  by_cases L:e=o
  · rw [L,sub_self];exact dvd_zero _
  have K:Exact 3 0 ((e.val:ℤ)-o.val):=by
    refine ⟨by simp,?_⟩
    rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
    simpa [eq_comm] using L
  have P:=equal_tint (p:=3) (G.pre _ (pos_lt i h o) _ (pos_lt i h e)) (F₂.trans F₁.symm)
  rw [pos,pos,dy G.good.lip,dy (Lip.sub G.good.lip i)] at P ⊢
  let Z:=child (child z i) h
  have P₁:(3:ℤ)^(0+2)∣Z e.val-Z o.val:=by
    change (3:ℤ)^4∣3*(3*(Z e.val-Z o.val)) at P
    norm_num at P ⊢
    omega
  by_contra J
  have Q:¬(3:ℤ)^(0+1+2)∣Z e.val-Z o.val:=by
    change ¬(3:ℤ)^5∣3*(3*(Z e.val-Z o.val)) at J
    norm_num at J ⊢
    omega
  obtain ⟨r,R,W⟩:=sign (d:=2) K P₁ Q
  have H:=point_cost (by decide:0<1) e.val_lt K W
  rw [show load 1 2 r Z o.val=0 from blocked G D N F₁ R] at H
  exact (by decide:¬3^0≤0) H

theorem duet (G:Surface z ι)
    (D:Shape z i U₀ V E₀) (N:U₀≠V) (F₁:dot z i h o=U₀) (F₂:dot z i l e=U₀):
    (3:ℤ)^5∣z (pos i l e)-z (pos i h o):=by
  by_cases L:l=h
  · subst l;exact dim G D N F₁ F₂
  have K:=pos_exact L i e o
  have P:=equal_tint (p:=3) (G.pre _ (pos_lt i h o) _ (pos_lt i l e)) (F₂.trans F₁.symm)
  by_contra J
  obtain ⟨r,R,M⟩:=sign (d:=3) K P J
  have U:=G.project r R 3 (Or.inl rfl) _ (pos_lt i h o) 1 (by decide) _
    (union_subset (tuft_small i l (E₀ l)) (tuft_small i h (E₀ h))) (by
      intro w W
      rcases mem_union.mp W with W|W
      · obtain ⟨v,T,rfl⟩:=mem_image.mp W
        have E:dot z i l v=U₀:=by rw [D.value,ite_eq_right (mem_erase.mp T).1]
        exact pos_bonus (dim G D N F₂ E) _ K.1 M
      obtain ⟨v,T,rfl⟩:=mem_image.mp W
      have E:dot z i h v=U₀:=by rw [D.value,ite_eq_right (mem_erase.mp T).1]
      exact pos_bonus (dim G D N F₁ E) _ (by simp) (by simp [matchAt]))
  rw [card_union_of_disjoint (tuft_disjoint L i _ _),tuft_size,tuft_size] at U
  exact (by decide:¬2+2≤3^(2+1-(1+1))) U
end Torus.Pencil.Arbor.Depth.BranchRay.Apex
