import TorusFiveArborBranchRayApexSimple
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

theorem clash (G:Surface z ι)
    (K:6≤(bunch z f A i U₀).card) (L:6≤(bunch z f A h V).card)
    (N:h≠i):U₀=V:=by
  by_contra W
  let r:=(V-U₀)/(h-i)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr (Ne.symm W)) (sub_ne_zero.mpr N)
  have E:V-U₀=r*(h-i):=(div_mul_cancel₀ _ (sub_ne_zero.mpr N)).symm
  have P:Disjoint (patch z f A i U₀) (patch z f A h V):=by
    apply disjoint_left.mpr
    intro w W₁ W₂
    exact N ((patch_visible W₂).2.2.2.symm.trans (patch_visible W₁).2.2.2)
  rw [←patch_size] at K L
  obtain ⟨x,X⟩:=card_pos.mp (lt_of_lt_of_le (by decide:0<6) K)
  obtain ⟨X,C,Q,H⟩:=patch_visible X
  have M:=G.project r R 3 (Or.inl rfl) _ X 0 (by decide)
    (patch z f A i U₀ ∪ patch z f A h V) (by
      intro y Y
      rcases mem_union.mp Y with Y|Y <;> exact mem_range.mpr (patch_visible Y).1) (by
      intro y Y
      refine ⟨by simp,?_⟩
      rcases mem_union.mp Y with Y|Y
      · obtain ⟨Y,C₁,Q₁,H₁⟩:=patch_visible Y
        apply tint_match (G.pre _ X _ Y) (by rw [pow_zero,one_mul])
        simp [Q,Q₁,H,H₁]
      obtain ⟨Y,C₁,Q₁,H₁⟩:=patch_visible Y
      apply tint_match (G.pre _ X _ Y) (by rw [pow_zero,one_mul])
      simpa only [zero_add,Q,Q₁,H,H₁,Int.cast_sub,Int.cast_natCast] using E)
  rw [card_union_of_disjoint P] at M
  norm_num at M;omega

theorem bunch_cost (G:Surface z ι) (X:x<9) (N:h≠i)
    (Q:U₀-tint 3 3 z (put i x)=r*(h-i)):
    (bunch z f A h U₀).card≤cross 2 3 r z i x:=by
  have K:mass 3 2 3 z i x r h≤cross 2 3 r z i x:=
    single_le_sum (f:=mass 3 2 3 z i x r) (fun _ _=>Nat.zero_le _) (mem_univ h)
  apply le_trans _ K
  rw [mass,←card_filter]
  apply card_le_card
  intro w W
  obtain ⟨Y,B₁,L⟩:=mem_filter.mp W
  refine mem_filter.mpr ⟨Y,N,?_⟩
  apply tint_match (G.pre _ (put_lt (a:=2) i X) _ (put_lt (a:=2) h (mem_range.mp Y)))
    (by rw [pow_zero,one_mul])
  simpa only [zero_add,L,Int.cast_sub,Int.cast_natCast,put_cast] using Q

theorem idle (G:Surface z ι) (D:Shape z i U₀ V E₀) (j:F) (R:r≠0):
    load 2 3 r (child z i) (put j (E₀ j).val)=0:=by
  have K:=unequal G D
  let h:=i+(U₀-V)/r
  have N:h≠i:=by simp [h,div_ne_zero (sub_ne_zero.mpr K) R]
  obtain ⟨a,b,e,D₁⟩:=classify G h
  have M (t:F):Solid 3 2 ((fun _:ℕ=>(0:F)) ∘ put t) 0:=fun _ _=>rfl
  have H:=many (M h) D₁
  rw [←clash G (many (M i) D) H N] at H
  have X:=put_lt (a:=1) j (E₀ j).val_lt
  have Z:U₀-tint 3 3 z (put i (put j (E₀ j).val))=r*(h-i):=by
    change U₀-tint 3 3 z (lone i E₀ j)=r*(i+(U₀-V)/r-i)
    rw [D.alone,add_sub_cancel_left,mul_div_cancel₀ _ R]
  have C:=H.trans (bunch_cost G X N Z)
  have L:=G.edge r R _ (put_lt (a:=2) i X)
  rw [load_step G.good.lip] at L
  omega

theorem lone_constant (G:Surface z ι) (D:Shape z i U₀ V E₀) (h o:F):
    (3:ℤ)^5∣z (lone i E₀ h)-z (lone i E₀ o):=by
  by_cases L:h=o
  · rw [L,sub_self];exact dvd_zero _
  have K:=(D.alone h).trans (D.alone o).symm
  have V₁:=equal_tint (p:=3) (G.pre _ (pos_lt i o _) _ (pos_lt i h _)) K
  by_contra J
  obtain ⟨r,R,W⟩:=sign (d:=3) (pos_exact L i (E₀ h) (E₀ o)) V₁ J
  rw [pos,pos,matchAt,dx,dy G.good.lip,show 1+1+3=0+1+3+1 by decide,
    pow_succ' _ (0+1+3),mul_left_comm ((↑(3:ℕ):ℤ)^3*r.val) (↑(3:ℕ):ℤ)] at W
  have P:Exact 3 0 ((put h (E₀ h).val:ℤ)-put o (E₀ o).val):=by
    refine ⟨by simp,?_⟩
    rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
    simpa [put_cast,eq_comm] using L
  have T:=point_cost (by decide:0<2) (put_lt h (E₀ h).val_lt) P
    (d:=3) (r:=r) (z:=child z i) (Int.ModEq.mul_left_cancel' (by decide:(↑(3:ℕ):ℤ)≠0) W)
  rw [idle G D o R] at T
  exact (by decide:¬3^0≤0) T
end Torus.Pencil.Arbor.Depth.BranchRay.Apex
