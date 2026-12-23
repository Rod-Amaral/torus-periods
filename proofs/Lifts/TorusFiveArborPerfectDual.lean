import TorusFiveArborPerfectCore
namespace Torus.Decomposition
open Finset
open scoped Classical

variable {ι κ:Type} {E S T:Finset ι} {R A:ι→ι→Prop} {w g:ι→ℕ} {u v:ι} {k n:ℕ}


theorem Perfect.product (P:Perfect R E) (B:Bound R E w k) (D:Bound (Opp R) E g n) :
    ∑i∈E,w i*g i ≤ k*n := by
  induction k generalizing w with
  | zero =>
    have H (i) (X:i∈E):w i*g i=0:=by rw [Nat.eq_zero_of_le_zero (B.vertex X),zero_mul]
    rw [sum_eq_zero H,zero_mul]
  | succ k ih =>
    obtain ⟨T,L,C,W⟩:=P _ _ (by omega) B
    have H:=add_le_add (ih (decrement B W)) (D T L C)
    rw [Nat.succ_mul]
    apply le_trans _ H
    have Z:T=E.filter fun i=>i∈T:=by
      ext i
      exact ⟨fun X=>mem_filter.mpr ⟨L X,X⟩,fun X=>(mem_filter.mp X).2⟩
    conv_rhs=>rhs;rw [Z,sum_filter]
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro i _
    by_cases Q:i∈T
    · rw [drop,ite_eq_left Q,ite_eq_left Q,←Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    simp [drop,Q]

noncomputable def freq (F:Finset (Finset ι)) (i:ι) :=
  ∑T∈F,if i∈T then 1 else (0:ℕ)

theorem freq_sum (F:Finset (Finset ι)) (S:Finset ι) (w:ι→ℕ) :
    ∑i∈S,freq F i*w i = ∑T∈F, ∑i∈S.filter (fun i=>i∈T),w i := by
  simp only [freq,sum_mul,sum_filter,ite_mul,one_mul,zero_mul]
  rw [sum_comm]

theorem freq_total {F:Finset (Finset ι)}
    (H:∀T∈F,T⊆E ∧ ∑i∈T,w i=k) :
    ∑i∈E,freq F i*w i=F.card*k := by
  rw [freq_sum,←smul_eq_mul,←sum_const]
  apply sum_congr rfl
  intro T K
  have B:E.filter (fun i=>i∈T)=T:=by
    ext i
    exact ⟨fun X=>(mem_filter.mp X).2,fun X=>mem_filter.mpr ⟨(H T K).1 X,X⟩⟩
  rw [B,(H T K).2]

theorem meet_count (C:Clique R S) (I:Clique (Opp R) T) :
    (∑_i∈S.filter (fun i=>i∈T), (1:ℕ)) ≤ 1 := by
  rw [sum_const,smul_eq_mul,mul_one]
  apply card_le_one.mpr
  intro i X j Y
  exact coincide C I (mem_filter.mp X).1 (mem_filter.mp Y).1 (mem_filter.mp X).2 (mem_filter.mp Y).2

end Torus.Decomposition
