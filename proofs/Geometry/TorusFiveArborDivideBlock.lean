import TorusFiveArborDivideLaw
namespace Torus
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Chain
open Torus.Pencil Torus.Digits Torus.Tree
variable [Fact p.Prime] {x y l i j:ℕ} {z w:ℕ→ℤ} {s:ZMod p}

namespace Divide
open Torus.Pencil.Arbor.Depth
variable {U V R T X Y:ℤ} {D h c t:ℕ}

open Orders Peaks
omit [Fact p.Prime] in
theorem lastDeep (C:DecidedBy p (a+1) a (a+D) z):Deep p a (a+1) D z:=by
  intro x hx y hy i I A
  rcases I.eq_or_lt with rfl|e
  · exact C _ hx _ hy A
  have K:=((mod_nat.mp ((pow_dvd_pow _ (show a+1≤ i by omega)).trans A)).eq_of_lt_of_lt hx hy)
  rw [K,sub_self]
  exact dvd_zero _

theorem single (odd:2<p) (W:Feasible p 1 2 w) (s:ZMod p):
    ∃x<p^1,1≤slice 1 0 0 s w x:=by
  have J:1*(1+0+1)+heightIndex p 1<heightIndex p (1*1+1):=by
    rw [onePrice odd]
    have:=odd_index (by decide:1<1*1+1) odd
    omega
  obtain ⟨x,hx,L⟩:=Chain.price (a:=1) (d:=0) W (by decide:0<1) J s
  refine ⟨x,hx,?_⟩
  apply L.trans_le
  apply sum_le_sum
  intro y _
  split
  · exact le_rfl
  next A=>simp [wt,A]

theorem blocked (odd:2<p) (H:Feasible p (a+1) (a+D+2) z)
    (E:Deep p a (a+1) D z) (X:x<p^a) (s:ZMod p):
    exterior (a+1) D a s z x=0:=by
  obtain ⟨w,W,I⟩:=tail (b:=0) H E X
  obtain ⟨u,hu,L⟩:=single odd W s
  have R:=slice_scale (J:=0) I s 0 hu
  simp only [zero_add,add_zero] at R
  have Z:=I.2 0 (Nat.pow_pos (prime p).pos) u hu
  rw [mul_zero,add_zero,add_comm D a] at Z
  have A:(p:ℤ)^a∣(↑(x+p^a*u):ℤ)-x:=by
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,add_sub_cancel_left]
    exact dvd_mul_right _ _
  rw [unchanged A (show (p:ℤ)^(a+D)∣_ from ⟨_,Z⟩)]
  have C:=separate (show a<a+1 by omega) |>.trans
    (top_limit (d:=D) H.free (by omega) (I.lt hu) s)
  have:=Nat.le_mul_of_pos_right (p^a) L
  omega

#print axioms blocked

end Divide

end Chain

end Torus
