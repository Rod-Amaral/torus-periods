import TorusFiveArborLocalTail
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

open Orders
theorem DeepAt.blocked (odd:2<p) (H:Feasible p (a+1) (a+D+2) z)
    (E:DeepAt p a (a+1) D z x) (X:x<p^a) (s:ZMod p):
    exterior (a+1) D a s z x=0:=by
  obtain ⟨w,W,I⟩:=E.tail (b:=0) H X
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

theorem DeepAt.fast (odd:2<p) (H:Feasible p (a+1) (a+D+2) z)
    (E:DeepAt p a (a+1) D z x) (hx:x<p^a) (hy:y<p^a):Fast p a D z x y:=by
  intro j J A Q
  have B:∃s:ZMod p,matchAt p D j s ((y:ℤ)-x) (z y-z x):=by
    by_cases C:(p:ℤ)^(j+D+1)∣z y-z x
    · exact ⟨0,by simpa [matchAt,Int.modEq_zero_iff_dvd,show j+1+D=j+D+1 by omega] using C⟩
    obtain ⟨s,_,K⟩:=slopeExists A (show Exact p (j+D) (z y-z x) from ⟨Q,C⟩)
    exact ⟨s,K⟩
  obtain ⟨s,K⟩:=B
  have Y:=hy.trans_le (Nat.pow_le_pow_right (prime p).pos (Nat.le_succ a))
  have L:wt a D s ((y:ℤ)-x) (z y-z x)≤exterior (a+1) D a s z x:=
    single_le_sum (f:=fun y:ℕ=>wt a D s ((y:ℤ)-x) (z y-z x))
      (fun _ _=>Nat.zero_le _) (mem_range.mpr Y)
  rw [wt_exact s D J A,ite_eq_left K,E.blocked odd H hx s] at L
  exact (Nat.pow_pos (prime p).pos).not_ge L

theorem Almost.lastShort (odd:2<p) (H:Feasible p (a+1) (a+D+2) z)
    (E:Almost p a (a+1) D z):Short p a D z:=by
  intro x hx y hy j J A
  have Q:x≠y:=by
    rintro rfl
    exact A.2 (by rw [sub_self];exact dvd_zero _)
  rcases E _ hx _ hy Q with T|T
  · exact T.fast odd H hx hy j J A
  exact (T.fast odd H hy hx).symm j J A

theorem reverseAlmost (odd:2<p) (H:Feasible p (a+1) (a+D+2) z)
    (E:Almost p a (a+1) D z):
    Feasible p a (a+D) z ∧ Short p a D z:=by
  have S:=E.lastShort odd H
  exact ⟨projectAlmost H (by omega) E S,S⟩

theorem almostRepeat (odd:2<p):
    (∃z,Feasible p (a+1) (a+d+1+2) z ∧ Almost p a (a+1) (d+1) z) ↔
      ∃z,Feasible p a (a+d+1) z ∧ ∃s:ZMod p,∀x<p^a,load a d s z x=0:=by
  constructor
  · rintro ⟨z,H,E⟩
    rw [add_assoc a d 1] at H ⊢
    obtain ⟨W,S⟩:=reverseAlmost odd H E
    exact ⟨z,W,0,(short_iff z).mp S⟩
  intro B
  obtain ⟨z,H,C⟩:=(repeat_iff odd).mpr B
  rw [add_assoc a d 1] at C
  have E:=lastDeep C
  exact ⟨z,H,fun _ _ _ _ _=>.inl (fun _ hx _=>E _ hx)⟩

#print axioms reverseAlmost
#print axioms almostRepeat

end Divide

end Chain

end Torus
