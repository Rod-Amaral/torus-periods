import TorusFiveArborLong
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

variable {m:ℕ}

def amount (m:ℕ) (z:ℕ→ℤ) (p:ℤ):ℕ :=
  ∑x∈range (3^m),if z x≡p [ZMOD (3:ℤ)^4] then 1 else 0

theorem member4 (H:0<amount m z p):
    ∃x<3^m,z x≡p [ZMOD (3:ℤ)^4]:=by
  by_contra! h
  exact H.ne' (sum_eq_zero (s:=range (3^m)) fun x hx=>ite_eq_right (h x (mem_range.mp hx)))

theorem amount_congr (m:ℕ) (z:ℕ→ℤ) (E:p≡q [ZMOD (3:ℤ)^4]):
    amount m z p=amount m z q:=by
  unfold amount
  simp only [show ∀ x:ℕ,z x ≡p [ZMOD (3:ℤ)^4] ↔ z x ≡q [ZMOD (3:ℤ)^4] from
    fun _=>⟨fun U=>U.trans E,fun U=>U.trans E.symm⟩]

theorem rootDiff (T:¬Active (root 3 z)) (L:Lip 3 z) (i j:K) (x y:ℕ):
    z (put j y)-z (put i x)=3*(child z j y-child z i x):=by
  have E:root 3 z j=root 3 z i:=Classical.byContradiction fun h=>T ⟨j,i,h⟩
  rw [digit_div L j y,digit_div L i x,E]
  norm_num;ring

theorem match4 (T:¬Active (root 3 z)) (L:Lip 3 z) (x y:ℕ) (i j r:K):
    matchAt 3 4 0 r ((put j y:ℤ)-put i x) (z (put j y)-z (put i x)) ↔
      child z j y ≡ augment (child z i x) 3 (r*(j-i)) [ZMOD (3:ℤ)^4]:=by
  have E:=weight_tag (s:=0) 3 (child z i x) (child z j y) ((put j y:ℤ)-put i x) r
  simp only [pow_zero,one_mul,Int.cast_sub,Int.cast_natCast,put_cast,add_zero] at E
  rw [←E,rootDiff T L]
  unfold matchAt
  norm_num
  rw [Int.modEq_iff_dvd,Int.modEq_iff_dvd]
  constructor
  · rintro ⟨k,H⟩
    exact ⟨k,by linarith⟩
  rintro ⟨k,H⟩
  exact ⟨k,by linarith⟩

theorem outside4 (T:¬Active (root 3 z)) (L:Lip 3 z)
    (E:child z i x≡augment p 3 v [ZMOD (3:ℤ)^4]) (r:K) (m:ℕ):
    Torus.Tree.cross m 4 r z i x=
      amount m (child z (i+1)) (augment p 3 (v+r))+
      amount m (child z (i-1)) (augment p 3 (v-r)):=by
  have piece (j:K) (N:j≠i):
      (∑y∈range (3^m),if j≠i ∧ matchAt 3 4 0 r ((put j y:ℤ)-put i x)
        (z (put j y)-z (put i x)) then 1 else 0)=
        amount m (child z j) (augment p 3 (v+r*(j-i))):=by
    have P:(augment (child z i x) 3 (r*(j-i))) ≡ augment p 3 (v+r*(j-i)) [ZMOD (3:ℤ)^4]:=
      (E.add_right _).trans (aug_plus p 3 v (r*(j-i)))
    rw [←amount_congr m _ P]
    simp only [amount,match4 T L,ne_eq,N,not_false_eq_true,true_and]
  obtain ⟨_,A,B,_⟩:=Group.trio i
  unfold Torus.Tree.cross
  rw [sum3 _ i,piece _ A.symm,piece _ B.symm]
  simp only [ne_eq,not_true_eq_false,false_and,↓reduceIte,sum_const_zero,zero_add,
    add_sub_cancel_left,mul_one,sub_right_comm i 1 i,sub_self,zero_sub,mul_neg,
    ←sub_eq_add_neg]

#print axioms outside4

end Torus.Pencil.Fuse.Arbor
