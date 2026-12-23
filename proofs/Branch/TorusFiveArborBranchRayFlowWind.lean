import TorusFiveArborBranchRayFlowSplit
namespace Torus.Pencil.Arbor.Depth.BranchRay.Flow
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a n m t d k b D x y q c j u v:ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l r:ZMod p} {X Z:ℤ}

theorem some (E:Exact p 0 X) (V:(p:ℤ)^D∣Z) (b:ℕ):
    ∃w∈Allowed p (b+1),matchAt p (w.1+D) 0 w.2 X Z:=by
  obtain ⟨u,T⟩:=V
  obtain ⟨w,W,M⟩:=some_class E (Z:=u) (by simp) b
  refine ⟨w,W,?_⟩
  rw [matchAt,T,show 0+1+(w.1+D)=D+(0+1+w.1) by omega,pow_add _ D,
    add_comm w.1 D,pow_add _ D,mul_assoc,mul_assoc]
  rw [matchAt,mul_assoc] at M
  exact Int.ModEq.mul_left' M

theorem crossing (P:Prefix p (m+1) D z) (i:ZMod p) (X:x<p^m) (b:ℕ):
    (p-1)*p^m≤wind m b D z i x:=by
  unfold wind cross
  rw [sum_comm]
  apply le_trans _ (sum_le_sum_of_subset (erase_subset i (univ:Finset (ZMod p))))
  have e:(p-1)*p^m=∑_∈univ.erase i,p^m:=by
    simp [card_erase_of_mem,ZMod.card]
  rw [e]
  apply sum_le_sum
  intro l L
  have N: l≠i:=(mem_erase.mp L).1
  rw [sum_comm]
  calc
    p^m=∑_∈range (p^m),1:=by simp
    _ ≤ _:=by
      apply sum_le_sum
      intro y Y
      have E:Exact p 0 ((put l y:ℤ)-put i x):=by
        refine ⟨by simp,?_⟩
        rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
        simpa [put_cast,eq_comm] using N
      obtain ⟨w,W,M⟩:=some E (P _ (put_lt i X) _ (put_lt l (mem_range.mp Y))) b
      apply le_trans _ (single_le_sum (fun _ _=>Nat.zero_le _) W)
      rw [ite_eq_left (And.intro N M)]

theorem late (L:Lip p z) (i:ZMod p) (m x b D:ℕ):
    wind m b D z i x+p*need p m b D (child z i) x≤need p (m+1) b D z (put i x):=by
  unfold wind need
  rw [mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro w _
  rw [toll,toll,load_step L,mul_add,←add_assoc]
  exact Nat.add_le_add_left (gap_branch L i _ _ _ _) _
end Torus.Pencil.Arbor.Depth.BranchRay.Flow
