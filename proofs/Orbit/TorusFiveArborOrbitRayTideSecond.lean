import TorusFiveArborOrbitRayTide
namespace Torus.Duplex.Ridge.Tide
open Rivulet
open Finset Dawn
open scoped Classical Pointwise
noncomputable section
variable {K m n h k d q:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable {f g h:G q} {x y z a b c e:ZMod q} {p r s:Pt q}

variable {S T:Finset (G q)} {u v:Pt q→ℤ}


theorem scale_off (Z:∑p,u p=0) (N:p≠r):
    (q:ℤ)*cross u p r= -cross u p p:=by
  have E:∑s,cross u p s=0:=by
    unfold cross
    rw [sum_comm]
    apply sum_eq_zero
    intro g _
    rw [←mul_sum,action,Z,mul_zero]
  have L (s:Pt q):cross u p s=cross u p r+
      if s=p then cross u p p-cross u p r else 0:=by
    by_cases C:s=p
    · subst s;simp
    rw [ite_eq_right C,add_zero]
    exact cross_off u (Ne.symm C) N
  rw [sum_congr rfl (fun s _=>L s)] at E
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sz,sum_ite_eq'] at E
  simp only [mem_univ,ite_true,size] at E
  linear_combination E

theorem scale_cross (Z:∑p,u p=0) (p r:Pt q):
    size q*q*cross u p r=Fintype.card (G q)*norm u*((if r=p then size q else 0)-1):=by
  by_cases H:r=p
  · subst r
    rw [ite_eq_left rfl,mul_right_comm,scale_diag,size]
    ring
  rw [ite_eq_right H,mul_assoc,scale_off Z (Ne.symm H),mul_neg,scale_diag]
  ring

theorem pair_square (u:Pt q→ℤ):
    ∑g:G q,(corr u g)^2=∑p,∑r,cross u p r*u p*u r:=by
  unfold corr
  simp_rw [sq,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  unfold cross
  rw [sum_mul,sum_mul]
  exact sum_congr rfl (fun g _=>by ring)

theorem second (Z:∑p,u p=0):
    (q:ℤ)*(∑g:G q,(corr u g)^2)=Fintype.card (G q)*(norm u)^2:=by
  apply mul_left_cancel₀ (show size q≠0 by unfold size;positivity)
  rw [pair_square,←mul_assoc,mul_sum]
  have E (p:Pt q):size q*q*(∑r,cross u p r*u p*u r)=
      Fintype.card (G q)*norm u*size q*(u p*u p):=by
    rw [mul_sum]
    have C (r:Pt q):size q*q*(cross u p r*u p*u r)=
        Fintype.card (G q)*norm u*u p*((if r=p then size q*u r else 0)-u r):=by
      rw [←mul_assoc,←mul_assoc,scale_cross Z]
      split <;> ring
    simp_rw [C]
    rw [←mul_sum,sum_sub_distrib,sum_ite_eq',Z]
    simp
    ring
  simp_rw [E]
  rw [←mul_sum]
  change _*norm u=_
  ring

theorem norm_bound (Z:∑p,u p=0):
    (∑g:G q,(corr u g)^2)≤8*q^2*(norm u)^2:=by
  have H:0<q:=(Fact.out:q.Prime).pos
  have Q:((Fintype.card (G q)):ℤ)≤(2*(q:ℤ))^3:=by
    exact_mod_cast (Rivulet.bound q).trans (Nat.pow_le_pow_left (by omega: q+1≤2*q) 3)
  apply le_of_mul_le_mul_left _ (show (0:ℤ)<q by exact_mod_cast H)
  rw [second Z]
  nlinarith only [mul_le_mul_of_nonneg_right Q (sq_nonneg (norm u))]

end
end Torus.Duplex.Ridge.Tide
