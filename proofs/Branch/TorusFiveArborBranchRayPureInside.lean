import TorusFiveArborBranchRayPureConstant
namespace Torus.Pencil.Arbor.Depth.BranchRay.Pure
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

theorem sign (E:Exact 3 j ((y:ℤ)-x)) (V:(3:ℤ)^(j+d)∣z y-z x)
    (Q:¬(3:ℤ)^(j+1+d)∣z y-z x):
    ∃r:F,r≠0 ∧ matchAt 3 d j r ((y:ℤ)-x) (z y-z x):=by
  obtain ⟨u,T⟩:=E.1
  have K:(u:F)≠0:=by
    intro N
    apply E.2
    rw [T,pow_succ]
    exact mul_dvd_mul_left _ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp N)
  have D:tint 3 (j+d) z y≠tint 3 (j+d) z x:=by
    intro N
    apply Q
    rw [show j+1+d=j+d+1 by omega]
    exact equal_tint V N
  refine ⟨_,div_ne_zero (sub_ne_zero.mpr D) K,?_⟩
  exact tint_match V T (div_mul_cancel₀ _ K).symm

theorem point_cost (J:j<m) (Y:y<3^m) (E:Exact 3 j ((y:ℤ)-x))
    (W:matchAt 3 d j r ((y:ℤ)-x) (z y-z x)):
    3^j≤load m d r z x:=by
  have L:=single_le_sum (f:=fun y:ℕ=>wt m d r ((y:ℤ)-x) (z y-z x))
      (fun _ _=>Nat.zero_le _) (mem_range.mpr Y)
  rwa [wt_exact r d J E,ite_eq_left W] at L

theorem blocked (G:Node 2 z f A B) (S:Solid 3 2 (f ∘ put i) A)
    (D:Shape z i U₀ V E₀) (N:U₀≠V) (F₁:dot z i h o=U₀) (R:r≠0):
    load 1 2 r (child (child z i) h) o.val=0:=by
  have K:∀u v r:F,u≠v → r≠0→1≤count u v (u+r)+count u v (u-r):=by decide
  have H:=G.good.restrict i
  have L:=cross_two (g_tint G S) (i:=h) (ZMod.val_lt o) F₁ r
  have W:=load_any (d:=2) H.free (put_lt h (ZMod.val_lt o)) R
  rw [load_step H.lip] at W
  rw [D.size,D.size] at L
  have :=K _ _ _ N R
  norm_num at W
  omega

theorem dim (G:Node 2 z f A B) (S:Solid 3 2 (f ∘ put i) A)
    (D:Shape z i U₀ V E₀) (N:U₀≠V) (F₁:dot z i h o=U₀) (F₂:dot z i h e=U₀):
    (3:ℤ)^5∣z (pos i h e)-z (pos i h o):=by
  by_cases L:e=o
  · rw [L,sub_self];exact dvd_zero _
  have K:Exact 3 0 ((e.val:ℤ)-o.val):=by
    refine ⟨by simp,?_⟩
    rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
    simpa [eq_comm] using L
  have P:=equal_g G (pos_lt i h o) (S _ (put_lt h o.val_lt))
    (pos_lt i h e) (S _ (put_lt h e.val_lt)) (F₂.trans F₁.symm)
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
  rw [show load 1 2 r Z o.val=0 from blocked G S D N F₁ R] at H
  exact (by decide:¬3^0≤0) H
end Torus.Pencil.Arbor.Depth.BranchRay.Pure
