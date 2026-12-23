import TorusFiveArborDoubleSelect
namespace Torus.Projection.Box.TwoAxes
open Finset Torus.Shear Rigid
open scoped Classical
variable {ι:Type} {p q a b k m n:ℕ} {S T V W:Finset ι} {i j:ι} {f:ι→Point}

variable {A B C:Axis ι} {u u₁:A.Play} {v v₁:B.Play} {x y:ℤ}

/-- No restrictions on labels, repetitions, or heights. -/
theorem layers (hp:p.Prime) (hq:q.Prime) (co:(p^a).Coprime (q^b))
    (H:AffineTest (p^a*q^b) k f V):Layers (p^a*q^b) f k V:=by
  induction k generalizing V with
  | zero=>
    rcases V.eq_empty_or_nonempty with h|⟨x,h⟩
    · rw [h];exact .none
    have X:=H 0 (f x).1
    exact False.elim (notMem_empty x ((card_eq_zero.mp X) ▸
      (show x∈pick (p^a*q^b) (fun y=>0*y+(f x).1) f V from mem_filter.mpr ⟨h,by simp⟩)))
  | succ k ih=>
    obtain ⟨W,Y,T⟩:=get hp hq co (Nat.succ_pos k) H
    exact .next Y T (ih (peel H Y T))

/-- The two heights at the width primes are both unrestricted. -/
theorem two_free [Fintype ι] (hp:p.Prime) (hq:q.Prime) (ne:p≠q)
    (H:Cap (p^a*q^b) n f) (size:Fintype.card ι=2*(p^a*q^b)):
    ∃W:Finset ι,Sheet (p^a*q^b) f W ∧ Sheet (p^a*q^b) f (univ \ W) ∧ W.card=p^a*q^b ∧
      (univ \ W).card=p^a*q^b:=by
  have N:=Nat.mul_pos (Nat.pow_pos hp.pos (n:=a)) (Nat.pow_pos hq.pos (n:=b))
  have C:=(Nat.coprime_primes hp hq).mpr ne
  have T:=two_test N H size
  obtain ⟨W,Y,R⟩:=get hp hq ((C.pow_left a).pow_right b) (by decide:0<2) T
  have U:Sheet (p^a*q^b) f W:=(all_choices N).mp R
  have V:Sheet (p^a*q^b) f (univ \ W):=(all_choices N).mp (peel (k:=1) T Y R)
  exact ⟨W,U,V,U.count N,V.count N⟩

#print axioms layers
#print axioms two_free

end Torus.Projection.Box.TwoAxes
