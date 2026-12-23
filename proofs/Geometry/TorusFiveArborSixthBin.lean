import TorusFiveArborSixthMark
namespace Torus.Pencil.Trio.Reach
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

open Torus.Pencil.Trio.Gain
variable {h m:ZMod 3} {p q:ℤ} {W:ℕ→ℤ}

namespace Sixth
open Torus.Pencil.Arbor Torus.Pencil.Fuse.Arbor

def population (z:ℕ→ℤ) (p:ℤ) (r i c:T):ℕ:=
   ∑x∈range (3^3),if z (put i x)≡p [ZMOD (3:ℤ)^2] ∧ mark z p 2 r i x=c then (1:ℕ) else 0

def sizeAt (z:ℕ→ℤ) (p:ℤ) (i:T):ℕ:=
   ∑x∈range (3^3),if z (put i x)≡p [ZMOD (3:ℤ)^2] then (1:ℕ) else 0

theorem sizeEq (z:ℕ→ℤ) (p:ℤ) (r i:T):
    sizeAt z p i=population z p r i 0+population z p r i 1+population z p r i 2:=by
  have B:sizeAt z p i=∑c:T,population z p r i c:=by
    unfold population sizeAt
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    by_cases h:z (put i x)≡p [ZMOD (3:ℤ)^2] <;> simp only [h,true_and,false_and] <;> simp
  rw [B,three 0 1 2 (by decide) (by decide) (by decide),sum_insert (by decide),
    sum_insert (by decide),sum_singleton,add_assoc]

theorem Slice.cap (D:Slice z r) (p:ℤ) (i c:T):population z p r i c≤26:=by
  have X:∃x<3^3,¬(z (put i x)≡p [ZMOD (3:ℤ)^2] ∧ mark z p 2 r i x=c):=by
    by_contra! h
    apply D.changes i
    intro x hx y hy
    obtain ⟨A,B⟩:=h x hx
    obtain ⟨U,V⟩:=h y hy
    have H:=(mark_same A U).mp (B.trans V.symm)
    rw [Int.modEq_iff_dvd,dy D.H.lip,Nat.cast_ofNat,pow_succ'] at H
    exact (mul_dvd_mul_iff_left (by decide:(3:ℤ)≠0)).mp H
  obtain ⟨x,hx,N⟩:=X
  have L:population z p r i c<∑_∈range (3^3),(1:ℕ):=by
    apply sum_lt_sum
    · intro y _;split <;> decide
    refine ⟨x,mem_range.mpr hx,?_⟩
    rw [ite_eq_right N]
    decide
  norm_num at L
  omega

theorem Slice.joint (D:Slice z r) (li:l≠i) (mi:m≠i) (ml:m≠l)
    (A:0<population z p r i c):population z p r l c+population z p r m c≤9:=by
  obtain ⟨x,hx,H⟩:=exists_ne_zero_of_sum_ne_zero A.ne'
  have P:z (put i x)≡p [ZMOD (3:ℤ)^2] ∧ mark z p 2 r i x=c:=by
    by_contra! v
    exact H (ite_eq_right (by simpa using v))
  have X:=D.low _ (put_lt i (mem_range.mp hx))
  rw [load_step D.H.lip,cross,three i l m li.symm mi.symm ml.symm,
    sum_insert (by simp [li.symm,mi.symm]),sum_insert (by simp [ml.symm]),sum_singleton] at X
  have U (t:T) (N:t≠i):population z p r t c≤
      ∑y∈range (3^3),if t≠i ∧ matchAt 3 2 0 r ((put t y:ℤ)-put i x)
        (z (put t y)-z (put i x)) then 1 else 0:=by
    apply sum_le_sum
    intro y _
    split
    · next e=>exact (ite_eq_left ⟨N,(mark_iff P.1 e.1).mp (P.2.trans e.2.symm)⟩).ge
    exact Nat.zero_le _
  exact (Nat.add_le_add (U l li) (U m mi)).trans (by omega)

#print axioms Slice.cap
#print axioms Slice.joint

end Sixth

end Torus.Pencil.Trio.Reach
