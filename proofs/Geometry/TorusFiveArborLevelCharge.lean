import TorusFiveArborLevelSplit
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

variable {M₀ N₀:ℕ} {Z₀:ℕ→ℤ}

theorem scantFrom (H:Feasible p (a+2) n z) (P:Prefix p (a+2) t z)
    (Q:Silent p a (t+1) (child z j)) (two:Vacant p a B 2 (child z j))
    (small:∀x<p^(a+1),2*(∑r∈units p,cross (a+1) t r z j x)<3*p^(a+1)):
    Scant p (a+1) B (t+1) z:=by
  obtain ⟨x,hx,S,c,G⟩:=two
  refine ⟨put j x,put_lt j hx,?_,S,c,?_⟩
  · rw [sum_product, sum_range_succ]
    have L: (∑ d ∈ range t,∑ r ∈ units p,load (a+2) d r z (put j x))=0:=by
      apply sum_eq_zero
      intro d hd
      apply sum_eq_zero
      intro r hr
      have g:=mem_range.mp hd
      have U:=mem_units.mp hr
      rw [load_step H.lip,noDebit (P.lower (Nat.succ_le_of_lt g)) hx U,
        Q _ hx d (by omega) r U]
      simp
    have R:(∑r∈units p,load (a+2) t r z (put j x))=∑r∈units p,cross (a+1) t r z j x:=by
      apply sum_congr rfl
      intro r hr
      rw [load_step H.lip,Q _ hx t (Nat.lt_succ_self _) r (mem_units.mp hr)]
      simp
    change 2*((∑ d ∈ range t,∑ r ∈ units p,load (a+2) d r z (put j x))+
      ∑r∈units p,load (a+2) t r z (put j x))<_
    rw [L,zero_add,R]
    exact small _ hx
  intro w hw
  obtain ⟨M,R⟩:=G _ hw
  refine ⟨?_,M,R.branch H⟩
  obtain ⟨N,_,y,hy,_,E⟩:=R
  by_contra! h
  rw [Q _ hy _ h _ N] at E
  exact (Nat.pow_pos (prime p).pos).ne' E.symm

theorem Stage.charge (E:Stage p M₀ N₀ Z₀ A h D s b (a+1) (a+2+(B+1)) z)
    (odd:2<p) (N:s≠0) (short:D≤a+(t+1)) (small:t+b<D) (enough:¬Scant p (a+1) B (t+1) z)
    (v:Tint p (a+2) t z f) (M:Majority p (a+1) (f ∘ put i) V)
    (C:Solid p (a+1) (f ∘ put j) W) (ne:V≠W)
    {g:ℕ→Prop} [DecidablePred g] (cond:∀u<p^(a+2),f u≠W → g u):
    3*p^(a+1)≤2*((range (p^(a+2))).filter g).card:=by
  by_contra! K
  have Q:=(heavySplit E.good v M C ne).2
  have E':Stage p M₀ N₀ Z₀ A h D s b (a+1) (a+1+(B+1)+1) z:=by
    rw [show a+1+(B+1)+1=a+2+(B+1) by omega]
    exact E
  have T:=(E'.down j).double odd N (by omega) (by omega) short (by omega) Q
  apply enough (scantFrom E.good (tintPre v) Q T ?_)
  intro x hx
  have L:=crossBound (i:=j) (g:=g) v hx (fun u hu n=>cond u hu
    (fun e=>n (e.trans (C x hx).symm)))
  exact (Nat.mul_le_mul_left 2 L).trans_lt K

#print axioms Stage.charge

end Depth

end Torus.Pencil.Arbor
