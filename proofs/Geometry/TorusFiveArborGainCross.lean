import TorusFiveArborGainSelect
namespace Torus.Pencil.Trio.Gain
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

theorem match3 (H:Narrow b z) (r i j k l u v:T):
    matchAt 3 2 0 r ((put l (pos u v):ℤ)-put i (pos j k))
      (z (put l (pos u v))-z (put i (pos j k))) ↔
      color (child z l) u v=color (child z i) j k+r*(l-i):=by
  have E:root 3 z l=root 3 z i:=Classical.byContradiction fun g=>H.flat ⟨l,i,g⟩
  have N:root 3 (child z l) u=root 3 (child z i) j:=by
    have d:=H.two _ (put_lt i (pos_in j k)) _ (put_lt l (pos_in u v))
    rw [digit_div H.good.lip l,digit_div H.good.lip i,E,add_sub_add_left_eq_sub,
       ←mul_sub,Nat.cast_ofNat,sq,Int.mul_dvd_mul_iff_left (by decide:(3:ℤ)≠0)] at d
    have eq:child z i (pos j k)≡child z l (pos u v) [ZMOD (3:ℕ)]:=Int.modEq_iff_dvd.mpr d
    rw [←ZMod.intCast_eq_intCast_iff,pos,pos,residue (H.row i).good.lip,
       residue (H.row l).good.lip] at eq
    exact eq.symm
  have m {A B:ℤ}: (3:ℤ)^2*A≡(3:ℤ)^2*B [ZMOD (3:ℤ)^2*3] ↔ A≡B [ZMOD 3]:=
    ⟨fun h=>Int.ModEq.mul_left_cancel' (by decide:(3:ℤ)^2≠0) h,fun h=>h.mul_left'⟩
  rw [matchAt,pos,pos,digit_div H.good.lip l,digit_div H.good.lip i,E,
    digit_div (H.row l).good.lip u,digit_div (H.row i).good.lip j,N,
    add_sub_add_left_eq_sub,←mul_sub,add_sub_add_left_eq_sub,←mul_sub,Nat.cast_ofNat,
    ←mul_assoc (3:ℤ) 3,←sq,show 0+1+2=2+1 by decide,pow_succ _ 2,mul_assoc,m,
    show (3:ℤ)=↑(3:ℕ) from rfl,←ZMod.intCast_eq_intCast_iff _ _ 3]
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast,
    ZMod.natCast_zmod_val,color,root]
  constructor <;> intro a <;> linear_combination a

def counts (z:ℕ→ℤ) (i:T):T→ℕ:=count (child z i)

def charge (f:T→T→ℕ) (i c r:T):ℕ:=
  f (i+1) (c+r)+f (i-1) (c-r)

theorem cross3 (H:Narrow b z) (E:color (child z i) j k=c) (r:T):
    cross 2 2 r z i (pos j k)=charge (counts z) i c r:=by
  rw [cross,neighbors i]
  have F (l:T) (D:l≠i):
      (∑y∈range (3^2),if l≠i ∧ matchAt 3 2 0 r ((put l y:ℤ)-put i (pos j k))
        (z (put l y)-z (put i (pos j k))) then 1 else 0)=
        counts z l (c+r*(l-i)):=by
    rw [sum_digits 3 1,counts,count]
    apply sum_congr rfl
    intro u _
    rw [sum_digits 3 0]
    simp only [pow_zero,sum_range_one,put_zero,←show ∀u v:T,pos u v=put u v.val from fun _ _=>rfl,
      D,ne_eq,not_false_eq_true,true_and,match3 H,E]
  rw [F (i+1) (by simp),F (i-1) (by simp),charge]
  simp [sub_eq_add_neg]

def high (z:ℕ→ℤ) (r:T):ℕ:=peak 3 2 r z 0

theorem charge_le (H:Narrow b z) (P:0<counts z i c) (r:T):
    charge (counts z) i c r≤high z r:=by
  obtain ⟨j,k,E⟩:=occupied P
  have X:=put_lt i (pos_in j k)
  rw [high,←peak_eq X (by decide) (H.two _ (by decide) _ X),peak,load_step H.good.lip,
    cross3 H E]
  omega

theorem charge_exact (H:Narrow b z) (E:color (child z i) j k=c)
    (F:5≤waste 3 2 b (child z i) (put j k.val)) (N:r≠0):
    high z r=charge (counts z) i c r+3*pile (child z i) c r:=by
  have X:=put_lt i (pos_in j k)
  rw [high,←peak_eq X (by decide) (H.two _ (by decide) _ X),H.tie (pos_in j k) F N,
    cross3 H E,pile_at (H.row i) E]
  rfl

#print axioms charge_le
#print axioms charge_exact

end Torus.Pencil.Trio.Gain
