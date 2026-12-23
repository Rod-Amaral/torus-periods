import TorusFiveArborOrbitRayFoldMany
namespace Torus.Duplex.Ridge
open Digits Ovals Finset
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z N:ℕ}
variable {F:Board q a b t} {T:Finset (Fin t)} {X:ZMod 2}


theorem integer_loss [Fact q.Prime] (odd:2<q) (hs:F.holds X T (q^k)) (n:ℕ) (hn:k+n=b):
    ∃z:ℕ,T.card≤(F.solids X T).card+2*z ∧ T.card+(q-2)*z≤q^n:=by
  induction n generalizing k T with
  | zero=>
    have H:F.solids X T=T:=by
      apply filter_eq_self.mpr
      intro i hi u
      rw [show k=b by omega] at hs
      exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hs i hi u i hi 0)
    rw [show k=b by omega] at hs
    have :=leaf odd hs
    refine ⟨0,?_,?_⟩ <;> simp [H,this]
  | succ n ih=>
    by_cases sm:T.card≤2
    · have h:0<q^n:=by positivity
      have uc:=Nat.mul_le_mul_right q h
      rw [pow_succ]
      exact ⟨1,by omega,by omega⟩
    let D:=F.next X (q^k)
    have U (z:ZMod q):=ih (child hs (by omega) (by omega) z) (by omega)
    choose g G K using U
    have I:=sum_le_sum (s:=univ) (fun z (_:z∈(univ:Finset (ZMod q)))=>G z)
    have J:=sum_le_sum (s:=univ) (fun z (_:z∈(univ:Finset (ZMod q)))=>K z)
    have R:∑z:ZMod q,(T.filter fun i=>D i=z).card=T.card:=by
      simpa using sum_card_fiberwise_eq_card_filter T univ D
    have W:∑z:ZMod q,(F.solids X (T.filter fun i=>D i=z)).card=
        (F.solids X T).card:=by
      simpa only [Board.solids,filter_filter,mem_univ,and_true,true_and,and_comm] using
        sum_card_fiberwise_eq_card_filter (F.solids X T) univ D
    unfold D at W R
    rw [sum_add_distrib,R,W,←mul_sum] at I
    rw [sum_add_distrib,R,←mul_sum,sum_const,card_univ,ZMod.card,smul_eq_mul] at J
    rw [pow_succ']
    exact ⟨_,I,J⟩

end Torus.Duplex.Ridge
