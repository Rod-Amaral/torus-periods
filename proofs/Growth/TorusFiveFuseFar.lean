import TorusFiveFuseMatch
namespace Torus.Pencil.Fuse
open Finset

open Torus.Tree
variable {z:ℕ→ℤ} {p q:ℤ} {a b i j k l u v w r:K} {x y d h:ℕ}

theorem unpack (h:k∈bucket z a p i j u) :
    ∃c:ℤ,z (addr a i j k)=p+27*u.val+81*c:=by
  obtain ⟨c,H⟩:=Int.modEq_iff_dvd.mp (mem_filter.mp h).2.symm
  exact ⟨c,by linear_combination H⟩

theorem plain (h:k∈bucket z a p i j 0) :∃c:ℤ,z (addr a i j k)=p+81*c:=by
  simpa using unpack h

theorem available (D:Double z a p u) (i j:K) : ∃k,k∈bucket z a p i j u :=
  card_pos.mp (by rw [D.one];decide)

theorem other (i:K) (nr:r≠0) (nu:u≠0) : ∃l,l≠i ∧ u=r*(l-i):=by
  refine ⟨u/r+i,?_,?_⟩
  · simpa using div_ne_zero nu nr
  · rw [add_sub_cancel_right,mul_div_cancel₀ _ nr]

theorem far1 (D:Double z a p u) (C:k∈bucket z a p i j 0) (l:K) (nr:r≠0):
    ∃y:ℕ,y<81 ∧ y≠addr a i j l ∧ 0<power z (addr a i j k) y 1 r:=by
  obtain ⟨m,n,L⟩:=other j nr D.ne
  obtain ⟨t,ht⟩:=available D i m
  obtain ⟨c,H⟩:=unpack ht
  obtain ⟨w,W⟩:=plain C
  refine ⟨addr a i m t,lt _ _ _ _,?_,lt_of_lt_of_le (by decide:0<3^2) ?_⟩
  · intro h
    have := congrArg (fun x:ℕ=>((x/3/3:ℕ):K)) h
    simp only [addr,put_div,put_cast] at this;contradiction
  refine earns (h:=2) (X:=(m.val:ℤ)-j.val+3*t.val-3*k.val) (Y:=u.val+3*c-3*w)
    (by decide) ?_ ?_ ?_ ?_
  · simp only [addr,put,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat];ring
  · simpa [show (3:K)=0 by decide] using sub_ne_zero.mpr n
  · rw [H,W];ring
  · simpa [show (3:K)=0 by decide] using L

theorem far2 (D:Double z a p u) (C:k∈bucket z a p i j 0) (l:K) (nr:r≠0):
    ∃y:ℕ,y<81 ∧ y≠addr a i j l ∧ 0<power z (addr a i j k) y 2 r:=by
  obtain ⟨m,n,L⟩:=other i nr D.ne
  obtain ⟨t,ht⟩:=available D m j
  obtain ⟨c,H⟩:=unpack ht
  obtain ⟨w,W⟩:=plain C
  refine ⟨addr a m j t,lt _ _ _ _,?_,lt_of_lt_of_le (by decide:0<3^1) ?_⟩
  · intro h
    have := congrArg (fun x:ℕ=>((x/3:ℕ):K)) h
    simp only [addr,put_div,put_cast] at this;contradiction
  refine earns (h:=1) (X:=(m.val:ℤ)-i.val+9*t.val-9*k.val) (Y:=u.val+3*c-3*w)
    (by decide) ?_ ?_ ?_ ?_
  · simp only [addr,put,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat];ring
  · simpa [show (9:K)=0 by decide] using sub_ne_zero.mpr n
  · rw [H,W];ring
  · simpa [show (3:K)=0 by decide,show (9:K)=0 by decide] using L

#print axioms far1
#print axioms far2

end Torus.Pencil.Fuse
