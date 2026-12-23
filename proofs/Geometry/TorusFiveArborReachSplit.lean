import TorusFiveArborReachShare
namespace Torus.Pencil.Trio.Reach
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

open Torus.Pencil.Trio.Gain
variable {h m:ZMod 3} {p q:ℤ} {W:ℕ→ℤ}

theorem pairCross (li:l≠i) (ut:u≠t) (d a:ℕ)
    (Q:∀j:T,j=t ∨ j=u → ∀y<3^a,matchAt 3 d 0 r
      ((put l (put j y):ℤ)-put i x) (z (pt3 l j y)-z (put i x))):
    2*3^a≤cross (a+1) d r z i x:=by
  rw [cross]
  apply le_trans _ (single_le_sum (fun _ _=>Nat.zero_le _) (mem_univ l))
  rw [sum_digits 3 a]
  have F:({t,u}:Finset T)⊆univ:=subset_univ _
  apply le_trans _ (sum_le_sum_of_subset F)
  have G:2*3^a=∑_∈({t,u}:Finset T),∑_∈range (3^a),(1:ℕ):=by simp [Ne.symm ut]
  rw [G]
  apply sum_le_sum
  intro j hj
  rw [mem_insert,mem_singleton] at hj
  apply sum_le_sum
  intro y hy
  exact (ite_eq_left ⟨li,Q j hj y (mem_range.mp hy)⟩).ge

theorem Cell.same (D:Cell z i) (k u:T):
    base z i k≡base z i u [ZMOD (3:ℤ)^4] ↔ root 3 (trim 4 z i) k=root 3 (trim 4 z i) u:=by
  have P:0<3^3:=by decide
  rw [base,base,pt3,pt3,Int.modEq_iff_dvd,D.diff (put_lt k P) (put_lt u P),pow_succ _ 3,
    Int.mul_dvd_mul_iff_left (by decide:(3:ℤ)^3≠0),←Int.modEq_iff_dvd,
    show (3:ℤ)=↑(3:ℕ) from rfl,←ZMod.intCast_eq_intCast_iff _ _ 3,
    residue D.first.lip,residue D.first.lip]

theorem Cell.common (D:Cell z i) (k u:T):
    base z i k≡base z i u [ZMOD (3:ℤ)^3]:=by
  have P:0<3^3:=by decide
  rw [base,base,pt3,pt3,Int.modEq_iff_dvd,D.diff (put_lt k P) (put_lt u P)]
  exact dvd_mul_right _ _

theorem Deep.split (D:Deep z i) (p:ℤ)
    (P:∀k:T,base z i k ≡ p [ZMOD (3:ℤ)^3]) (c:T) (N:c≠0):
    (∃k:T,base z i k≡p [ZMOD (3:ℤ)^4]) ∨
    (∃k:T,p-base z i k≡(3:ℤ)^3*c.val [ZMOD (3:ℤ)^4]):=by
  obtain ⟨j,t,F⟩:=D.varies
  obtain ⟨v,V⟩:=Int.modEq_iff_dvd.mp (P j)
  obtain ⟨w,W⟩:=Int.modEq_iff_dvd.mp (P t)
  have Y:(v:T)≠(w:T):=by
    intro E
    apply F
    apply (D.same j t).mp
    rw [Int.modEq_iff_dvd,pow_succ]
    rw [ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd] at E
    rw [show base z i t-base z i j=(3:ℤ)^3*(v-w) by rw [mul_sub,←V,←W];ring]
    exact mul_dvd_mul_left _ (dvd_sub_comm.mp E)
  have U (k:T) (m:ℤ) (e:p-base z i k=(3:ℤ)^3*m) (s:T) (R:(m:T)=s):
      p-base z i k≡(3:ℤ)^3*s.val [ZMOD (3:ℤ)^4]:=by
    rw [e,pow_succ]
    apply Int.ModEq.mul_left'
    rw [show (3:ℤ)=↑(3:ℕ) from rfl,←ZMod.intCast_eq_intCast_iff _ _ 3,
      Int.cast_natCast,ZMod.natCast_zmod_val]
    exact R
  have T3:∀u v c:T,u≠v → c≠0 → u=0 ∨ v=0 ∨ u=c ∨ v=c:=by decide
  rcases T3 _ _ _ Y N with A|A|A|A
  · have E:=U j v V 0 A
    simp only [ZMod.val_zero,Nat.cast_zero,mul_zero,Int.modEq_zero_iff_dvd] at E
    exact .inl ⟨j,Int.modEq_iff_dvd.mpr E⟩
  · have E:=U t w W 0 A
    simp only [ZMod.val_zero,Nat.cast_zero,mul_zero,Int.modEq_zero_iff_dvd] at E
    exact .inl ⟨t,Int.modEq_iff_dvd.mpr E⟩
  · exact .inr ⟨j,U j v V c A⟩
  exact .inr ⟨t,U t w W c A⟩

#print axioms Deep.split
#print axioms pairCross

end Torus.Pencil.Trio.Reach
