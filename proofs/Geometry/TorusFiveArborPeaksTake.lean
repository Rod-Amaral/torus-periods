import TorusFiveArborPeaksReduce
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}


namespace Peaks
open scoped Classical
variable {w v:ℕ→ℤ} {m l₀:ℕ} {g:ℕ→ℕ}

theorem Reduction.link (X:Reduction p a n D k z m w)
    (Y:Reduction p (a-k) m e b w l₀ v):
    Reduction p a n (D+e) (k+b) z l₀ v:=by
  have E:a-(k+b)=a-k-b:=(Nat.sub_sub ..).symm
  have T:=X.room
  have R:=Y.room
  refine ⟨by omega,by have:=X.cost;have:=Y.cost;omega,?_,?_,?_⟩
  · rw [E];exact Y.graph
  · intro j L
    rw [E]
    rw [add_assoc] at L
    exact Y.later _ (X.later _ L)
  rw [E]
  obtain ⟨u,hu,A⟩:=X.data
  obtain ⟨t,ht,B⟩:=Y.data
  refine ⟨u+p^k*t,?_,?_⟩
  · rw [pow_add,add_comm]
    exact lt_of_lt_of_le (Nat.add_lt_add_left hu _) (by
      rw [←Nat.mul_succ]
      exact Nat.mul_le_mul_left _ ht)
  intro x hx y hy
  have L (x:ℕ) (h:x<p^(a-k-b+1)):t+p^b*x<p^(a-k+1):=by
    rw [show a-k+1=b+(a-k-b+1) by omega,pow_add,add_comm]
    exact lt_of_lt_of_le (Nat.add_lt_add_left ht _) (by
      rw [←Nat.mul_succ]
      exact Nat.mul_le_mul_left _ h)
  have f₁ (x:ℕ):u+p^k*t+p^(k+b)*x=u+p^k*(t+p^b*x):=by rw [pow_add];ring
  rw [f₁,f₁,A _ (L x hx) _ (L y hy),B x hx y hy,
    show D+e+(k+b)=D+k+(e+b) by omega,pow_add _ (D+k),mul_assoc]

def steps (g:ℕ→ℕ) (D:ℕ):ℕ:=∑i∈range D,g i

theorem steps_shift (g:ℕ→ℕ) (t d:ℕ):
    steps g (t+d)=steps g t+steps (fun x=>g (t+x)) d:=by
  exact sum_range_add _ _ _

theorem steps_start (L:∀i<t,g i=1):steps g (t+1)=t+g t:=by
  unfold steps
  rw [sum_range_succ]
  congr 1
  exact (sum_congr rfl (fun i h=>L i (mem_range.mp h))).trans (by simp)

theorem take (safe:2<p ∨ D+1+a≤n) (H:Feasible p (a+1) n z)
    (lim:∀i≤D,g i≤1) (mark:∀i≤D,g i=0 → Weak p a i z)
    (last:g D=0) (room:steps g (D+1)≤a):
    ∃t≤D,∃m w,Reduction p a n (t+1) (steps g (t+1)) z m w:=by
  have Ex:∃t,g t=0 ∨ ¬Prefix p (a+1) (t+1) z:=⟨D,.inl last⟩
  let t:=Nat.find Ex
  have td:t≤D:=Nat.find_min' Ex (.inl last)
  have U (i:ℕ) (h:i<t):g i≠0 ∧ Prefix p (a+1) (i+1) z:=
    ⟨fun T=>Nat.find_min Ex h (.inl T),by by_contra v;exact Nat.find_min Ex h (.inr v)⟩
  have E:=steps_start (g:=g) (t:=t) (fun i h=>by
    have :=(U i h).1;have:=lim i (by omega);omega)
  have P:Prefix p (a+1) t z:=by
    by_cases J:t=0
    · rw [J];intro x hx y hy;rw [pow_zero];exact one_dvd _
    have G:=(U (t-1) (by omega)).2
    rwa [Nat.sub_add_cancel (by omega:1≤t)] at G
  have K:steps g (t+1)≤a:=le_trans
    (sum_le_sum_of_subset (range_mono (Nat.succ_le_succ td))) room
  refine ⟨t,td,?_⟩
  apply reduce (by omega) H
  rw [E] at K ⊢
  by_cases L:g t=0
  · obtain ⟨s,N,V⟩:=mark t td L
    exact (prefixSilent H P N (P.gap H.lip V)).pocket H.lip K
  have V:¬Prefix p (a+1) (t+1) z:=(Nat.find_spec Ex).resolve_left L
  rw [show g t=1 by have:=lim _ td;omega] at K ⊢
  obtain ⟨b,hb⟩:=Nat.exists_eq_add_of_le' K
  rw [hb,←add_assoc b t] at H P V ⊢
  exact firstPocket H P V

#print axioms Reduction.link
#print axioms take

end Peaks

end Depth

end Torus.Pencil.Arbor
