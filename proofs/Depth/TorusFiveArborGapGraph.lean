import TorusFiveArborGapSkew
namespace Torus.ArcGap
open Finset
variable {K I:Type} [Field K] {X Y:I→K}
noncomputable section

structure Graph (X Y:I→K):Prop where
  nz : ∀i,X i≠0
  sur : ∀t:K,t≠0 → ∃i,X i=t
  arc : ∀i j k, X i≠X j → X i≠X k → X j≠X k →
    (X j-X i)*(Y k-Y i)-(Y j-Y i)*(X k-X i)≠0

variable [Fintype K]

omit [Field K] in
theorem spare (size:7≤Fintype.card K) (a b c d e:K):
    ∃r:K,r≠a ∧ r≠b ∧ r≠c ∧ r≠d ∧ r≠e:=by
  classical
  by_contra! R
  let S:Finset K:={a,b,c,d,e}
  have T:univ⊆S:=by
    intro x _
    by_contra N
    simp [S] at N
    exact N.2.2.2.2 (R x N.1 N.2.1 N.2.2.1 N.2.2.2.1)
  have U:=card_le_card T
  rw [card_univ] at U
  have P:S.card≤5:=by
    unfold S
    refine le_trans (card_insert_le _ _) (Nat.succ_le_succ ?_)
    refine le_trans (card_insert_le _ _) (Nat.succ_le_succ ?_)
    refine le_trans (card_insert_le _ _) (Nat.succ_le_succ ?_)
    refine le_trans (card_insert_le _ _) (Nat.succ_le_succ ?_)
    exact le_of_eq (card_singleton _)
  omega

theorem Graph.three (G:Graph X Y) (size:7≤Fintype.card K) (z:K):
    ∃i j k, X i≠X j ∧ X i≠X k ∧ X j≠X k ∧ X i≠z ∧ X j≠z ∧ X k≠z:=by
  obtain ⟨a,A,L,_⟩:=spare size 0 z z z z
  obtain ⟨b,B,M,E,_⟩:=spare size 0 z a a a
  obtain ⟨c,C,N,F,H,_⟩:=spare size 0 z a b b
  obtain ⟨i,rfl⟩:=G.sur a A
  obtain ⟨j,rfl⟩:=G.sur b B
  obtain ⟨k,rfl⟩:=G.sur c C
  exact ⟨i,j,k,E.symm,F.symm,H.symm,L,M,N⟩

theorem Graph.notLine (G:Graph X Y) (size:7≤Fintype.card K)
    (a b c z:K) (ha:a≠0) (L:∀i,X i≠z → a*Y i=b*X i+c):False:=by
  obtain ⟨i,j,k,I,J,H,U,V,W⟩:=G.three size z
  apply G.arc i j k I J H
  apply mul_left_cancel₀ ha
  linear_combination (X j-X i)*L k W - (X k-X i)*L j V + (X k-X j)*L i U

theorem Graph.relCubic (G:Graph X Y) (size:7≤Fintype.card K)
    (R:Relation X Y):Cubic X Y:=by
  obtain ⟨a,b,c,d,e,N,H⟩:=R
  by_cases E:e=0
  · subst e
    by_cases D:d=0
    · subst d
      obtain ⟨i,j,k,I,J,K',_⟩:=G.three size 0
      have W:c=0:=by
        apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr I) (sub_ne_zero.mpr J)) (sub_ne_zero.mpr K'))
        linear_combination (X j-X k)*H i - (X i-X k)*H j + (X i-X j)*H k
      subst c
      have B:b=0:=by
        apply mul_left_cancel₀ (sub_ne_zero.mpr I)
        linear_combination H i - H j
      subst b
      have A:a=0:=by simpa using H i
      simp [A] at N
    refine ⟨-c/d,-b/d,-a/d,0,fun i=>?_⟩
    field_simp
    linear_combination X i * H i
  by_cases D:d=0
  · subst d
    refine ⟨0,-c/e,-b/e,-a/e,fun i=>?_⟩
    field_simp
    linear_combination H i
  obtain ⟨j,J⟩:=G.sur (-d/e) (div_ne_zero (neg_ne_zero.mpr D) E)
  have L:X j*e= -d:=(eq_div_iff E).mp J
  exfalso
  apply G.notLine size e (-c) (-b-c*X j) (X j) E
  intro i W
  apply mul_left_cancel₀ (sub_ne_zero.mpr W)
  linear_combination H i - H j - (Y i-Y j)*L

end
end Torus.ArcGap
