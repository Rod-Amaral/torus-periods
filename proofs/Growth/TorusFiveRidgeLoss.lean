import TorusFiveRidgeBranch
namespace Torus.Duplex.Ridge
open Digits Ovals Finset
variable {a b d m n k p q t j r l:ℕ} {u v w:ZMod q} {x y:ZMod 2}

variable {F:Board q a b t} {T:Finset (Fin t)}

open Fair (advance)
variable [Fact q.Prime]

theorem child (hs:F.holds x T (q^k)) (big:3≤T.card) (lt:k<b) (z:ZMod q) :
    F.holds x (T.filter fun i => F.next x (q^k) i = z) (q^(k+1)) := by
  intro i hi u j hj v
  obtain ⟨h,e⟩ := mem_filter.mp hi
  obtain ⟨h',e'⟩ := mem_filter.mp hj
  rw [pow_succ]
  exact advance (hs i h u j h' v)
    (((one_more hs big lt i h u).trans e).trans ((one_more hs big lt j h' v).trans e').symm)

open Classical in
noncomputable def Board.solids (F:Board q a b t) (x:ZMod 2) (T:Finset (Fin t)) :=
  T.filter (fun i => F.Solid (i,x))

theorem solid_count (odd:2<q) (hs:F.holds x T (q^k)) (n:ℕ) (hn:k+n=b) :
    q*T.card ≤ 2*q^n + (q-2)*(F.solids x T).card := by
  classical
  induction n generalizing k T with
  | zero =>
    have e:k=b := by omega
    rw [e] at hs
    have H : F.solids x T=T := by
      apply filter_eq_self.mpr
      intro i hi u
      exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hs i hi u i hi 0)
    have := leaf odd hs
    rw [H,pow_zero,Nat.sub_mul]
    have := Nat.mul_le_mul_right T.card odd.le
    omega
  | succ n ih =>
    by_cases sm:T.card ≤ 2
    · have h : 0<q^n := by positivity
      have lc := Nat.mul_le_mul_left q sm
      have uc := Nat.mul_le_mul_right q h
      rw [pow_succ]
      omega
    let D := F.next x (q^k)
    have sum := sum_le_sum (s:=univ) (fun z (_:z ∈ (univ:Finset (ZMod q))) =>
      ih (child hs (by omega) (by omega) z) (by omega))
    have R : ∑ z:ZMod q, (T.filter fun i => D i=z).card = T.card := by
      simpa using sum_card_fiberwise_eq_card_filter T univ D
    have W : ∑ z:ZMod q, (F.solids x (T.filter fun i => D i=z)).card =
        (F.solids x T).card := by
      simpa only [Board.solids,filter_filter,mem_univ,and_true, true_and, and_comm] using
        sum_card_fiberwise_eq_card_filter (F.solids x T) univ D
    rw [←mul_sum,sum_add_distrib,sum_const,card_univ,ZMod.card,smul_eq_mul] at sum
    unfold D at W R
    rw [R,←mul_sum,W] at sum
    rw [pow_succ,show 2*(q^n*q)=q*(2*q^n) by ring]
    exact sum

theorem solid_floor (odd:2<q) (F:Board q a b t) (x:ZMod 2) :
    q*t ≤ 2*q^b+(q-2)*(F.solids x univ).card := by
  have h : F.holds x univ (q^0) := by
    intro i _ u j _ v
    simp [Int.ModEq]
  simpa using solid_count odd h b (by omega)

#print axioms solid_floor
end Torus.Duplex.Ridge
