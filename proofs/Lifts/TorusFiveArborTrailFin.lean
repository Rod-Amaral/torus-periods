import TorusFiveArborTrailWeight
namespace Torus.Compression.Pivot.Majority.Rays.Fan
open Finset Torus.PrimeBudget
open scoped Classical

variable {ι:Type} {p n m t d a b h k : ℕ} {F G:ι→ℤ} {E:Finset ι}
variable {u v w:ι}


theorem Follows.subset (Q:Follows p m F G E) {S:Finset ι} (L:S⊆E) : Follows p m F G S :=
  fun _ U _ V=>Q _ (L U) _ (L V)

theorem weightLong (P:p.Prime) {A B:Fin k→ℤ} {S:Finset (Fin k)} {j:ℕ}
    (Q:Follows p m A B S) (n:ℕ) (D:j+n=m) (N:t<S.card)
    (R:share p A j S) :
    ∃u∈S,p^j*(S.card-1+bill p n t)≤∑v∈S.erase u,long p m (spot A B u) (spot A B v) := by
  induction n generalizing S j t with
  | zero =>
    rw [add_zero] at D
    subst j
    obtain ⟨u,U⟩:=card_pos.mp (show 0<S.card by omega)
    exact ⟨u,U,by simpa only [bill,add_zero] using leafLong Q U (R u U)⟩
  | succ n ih =>
    obtain ⟨T,L,C,Y,W⟩:=Torus.PrimeBudget.choose P.pos (show 0<S.card by omega) R
    have Z:t/p<T.card:=(Nat.div_lt_iff_lt_mul P.pos).mpr (by rw [mul_comm];omega)
    obtain ⟨u,U,H⟩:=ih (Q.subset L) (by omega:j+1+n=m) Z Y
    refine ⟨u,L U,?_⟩
    rw [split_sum L U]
    have K:p^j*(S.card-T.card)≤∑v∈S \ T,long p m (spot A B u) (spot A B v):=by
      rw [←card_sdiff_of_subset L,mul_comm,←smul_eq_mul,←sum_const]
      apply sum_le_sum
      intro v V
      obtain ⟨V,Z⟩:=mem_sdiff.mp V
      have X:=R _ (L U) _ V
      exact le_of_eq (Torus.PrimeBudget.lower (a:=m) (A:=spot A B u) (B:=spot A B v) P
        (by omega:j<m) (Q _ (L U) _ V _ (by omega) X) X (W _ U _ V Z)).symm
    refine le_trans ?_ (Nat.add_le_add K H)
    rw [pow_succ,mul_assoc,←mul_add]
    apply Nat.mul_le_mul_left
    have LT:=card_le_card L
    have C₁:=Nat.mul_le_mul_left (p-1) (show t/p≤T.card-1 by omega)
    have E:p*(T.card-1)=(p-1)*(T.card-1)+(T.card-1) := by
      calc
        _ = (p-1+1)*(T.card-1) := by rw [Nat.sub_add_cancel P.pos]
        _ = _ := by rw [add_mul,one_mul]
    rw [bill,mul_add,E]
    omega

theorem Clear.toll (C:Clear p m F G E) (P:p.Prime) (Q:Follows p m F G E)
    (N:t<E.card) : E.card-1+bill p m t≤p^m := by
  let e:Fin E.card ≃ ↥E := (Finset.equivFin E).symm
  let f:=fun i:Fin E.card=>(e i).val
  have I:Function.Injective f:=fun _ _ K=>e.injective (Subtype.ext K)
  have L:Clear p m (F ∘ f) (G ∘ f) univ:=by
    intro i _ j _ l _ ij il jl
    exact C _ (e i).property _ (e j).property _ (e l).property
      (fun K=>ij (I K)) (fun K=>il (I K)) (fun K=>jl (I K))
  have R:Follows p m (F ∘ f) (G ∘ f) univ:=fun i _ j _=>Q _ (e i).property _ (e j).property
  obtain ⟨i,U,K⟩:=weightLong P R m (zero_add m) (t:=t) (by simpa using N) (by intro i _ v _;simp)
  simpa using K.trans (covered L U)

end Torus.Compression.Pivot.Majority.Rays.Fan
