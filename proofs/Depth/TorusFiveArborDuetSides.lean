import TorusFiveArborDuetScene
namespace Torus.Pencil.Arbor.Depth.Duet
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan

theorem high_le (L:Lip 3 z) (i:F):high m t D (child z i)≤high (m+1) (t+1) D z:=by
  rw [high_sum L]
  exact single_le_sum (f:=fun i=>high m t D (child z i)) (fun _ _=>Nat.zero_le _) (mem_univ i)

theorem Scene.every (S:Scene a t D n z f A B)
    (M:high (a+t+2) t D z<groupSize 3 (a+t+2) f A):Each (a+t+1) f A:=by
  intro i
  by_contra V
  unfold Present at V
  push Not at V
  have K:Solid 3 (a+t+1) (f ∘ put i) B:=fun _ Y=>
    (S.colors _ (put_lt i Y)).resolve_left (V _ Y)
  apply M.not_ge
  apply card_le_card
  intro x X
  obtain ⟨R,Z⟩:=mem_filter.mp X
  exact mem_filter.mpr ⟨R,row_high S.proof S.tint S.depth K (mem_range.mp R)
    (fun G=>S.ne (Z.symm.trans G.symm)) (S.free _)⟩

theorem sizes (m:ℕ) (f:ℕ→F) (A:F):
    groupSize 3 (m+1) f A=∑i:F,groupSize 3 m (f ∘ put i) A:=by
  unfold groupSize
  simp only [card_filter]
  rw [sum_digits];rfl

theorem sum_seven (L:groupSize 3 m (f ∘ put i) A≤5*q)
    (R:∀l:F,l≠i→groupSize 3 m (f ∘ put l) A≤q):
    groupSize 3 (m+1) f A≤7*q:=by
  rw [sizes]
  have E (l:F):groupSize 3 m (f ∘ put l) A≤q+(if l=i then 4*q else 0):=by
    by_cases C:l=i
    · subst l;rw [ite_eq_left rfl];omega
    rw [ite_eq_right C,add_zero]
    exact R _ C
  have K:=sum_le_sum (s:=univ) (fun l _=>E l)
  rw [sum_add_distrib,sum_const,card_univ,ZMod.card,smul_eq_mul,sum_ite_eq',ite_eq_left (mem_univ _)] at K
  omega

theorem Scene.sides (S:Scene a (t+1) D (n+1) z f A B) (W:Both (a+t+2) f A B)
    (M:7*high (a+t+3) (t+1) D z<groupSize 3 (a+t+3) f A) (i:F):
    ∃l:F,l≠i ∧ Witness (a+t+2) t D (child z l) (f ∘ put l) B:=by
  by_contra! R
  let q:=high (a+t+3) (t+1) D z
  have J (l:F):high (a+t+2) t D (child z l)≤q:=high_le S.proof.good.lip l
  have L (l:F) (C:l≠i):groupSize 3 (a+t+2) (f ∘ put l) A≤q:=
    ((S.down W l).few (W.2 l) (R l C)).trans (J l)
  have size:q<3^(a+t+2):=by
    have X:7*q<3^(a+t+3):=M.trans_le group_le
    rw [pow_succ' 3 (a+t+2)] at X
    omega
  have V:=one_column S.colors S.ne S.proof S.tint (S.free A) S.depth L size
  have P:=low_plus (m:=a+t+2) (f:=f ∘ put i) (A:=A) (t:=t) (D:=D) (z:=child z i)
  apply M.not_ge
  apply sum_seven (i:=i) _ L
  have :=J i
  omega
end Torus.Pencil.Arbor.Depth.Duet
