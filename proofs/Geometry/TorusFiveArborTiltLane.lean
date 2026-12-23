import TorusFiveArborTiltMixed
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Near
open Transversal Strips
variable {x y:ℤ} {i j:ι} {W:Finset ι}

noncomputable def lane (p:ℕ) (f:ι→Point) (i:ι):ZMod p:=(f i).1

noncomputable def block (p:ℕ) (f:ι→Point) (V:Finset ι) (u:ZMod p):Finset ι:=
  V.filter fun i=>lane p f i=u

def reduce (p:ℕ) (f:ι→Point) (i:ι):Point:=((f i).1/p,(f i).2/p)

def Constant (p:ℕ) (f:ι→Point) (V:Finset ι):Prop:=
  ∀i∈V,∀j∈V,digit p f i=digit p f j

theorem difference {u v:ℤ} (e:(u:ZMod p)=(v:ZMod p)):
    u-v=(p:ℤ)*(u/p-v/p):=by
  have E:u%(p:ℤ)=v%(p:ℤ):= (ZMod.intCast_eq_intCast_iff _ _ p).mp e
  rw [mul_sub]
  have:=Int.emod_add_mul_ediv u (p:ℤ)
  have:=Int.emod_add_mul_ediv v (p:ℤ)
  omega

theorem Bound.lane [NeZero p] (H:Bound (p^(a+1)) f V) (Q:Constant p f V) (u:ZMod p):
    Bound (p^a) (reduce p f) (block p f V u):=by
  by_cases ne:V.Nonempty
  case neg=>rw [not_nonempty_iff_eq_empty.mp ne];intro t c;simp [block]
  obtain ⟨i,hi⟩:=ne
  intro t c
  apply le_trans _ (H t ((u.val:ℤ)-t*((f i).2%p)+p*c))
  apply card_le_card
  intro j hj
  obtain ⟨J,M⟩:=mem_filter.mp hj
  obtain ⟨B,C⟩:=mem_filter.mp J
  have C':((f j).1:ZMod p)=((u.val:ℤ):ZMod p):=by
    simp only [Int.cast_natCast,ZMod.natCast_zmod_val];exact C
  have dx: (f j).1=(u.val:ℤ)+(p:ℤ)*((reduce p f j).1):=by
    have d: (f j).1%p=(u.val:ℤ)%p:=(ZMod.intCast_eq_intCast_iff _ _ p).mp C'
    rw [Int.emod_eq_of_lt (show 0≤(u.val:ℤ) by omega) (by exact_mod_cast u.val_lt)] at d
    unfold reduce
    rw [←d];exact (Int.emod_add_mul_ediv _ _).symm
  have dy:(f j).2=(f i).2%p+(p:ℤ)*((reduce p f j).2):=by
    have d:(f j).2%p=(f i).2%p:=(ZMod.intCast_eq_intCast_iff _ _ p).mp (Q j B i hi)
    rw [←d];exact (Int.emod_add_mul_ediv _ _).symm
  refine mem_filter.mpr ⟨B,?_⟩
  rw [dx,dy,Nat.cast_pow,pow_succ',Int.modEq_iff_dvd]
  rw [Nat.cast_pow,Int.modEq_iff_dvd] at M
  convert mul_dvd_mul_left (p:ℤ) M using 1
  ring

theorem rise (hp:p.Prime) (x:lane p f i=lane p f j)
    (y:digit p f i=digit p f j) (G:Apart p a (reduce p f i) (reduce p f j)):
    Apart p (a+1) (f i) (f j):=by
  have ne:=Int.natCast_ne_zero.mpr hp.ne_zero
  unfold Apart reduce at G
  unfold Apart
  rw [difference (p:=p) (u:=(f j).1) (v:=(f i).1) x.symm,
      difference (p:=p) (u:=(f j).2) (v:=(f i).2) y.symm]
  constructor
  · rw [pow_succ',mul_dvd_mul_iff_left ne];exact G.1
  rintro (_|d) hd H
  · rw [pow_one];exact dvd_mul_right _ _
  rw [pow_succ',mul_dvd_mul_iff_left ne] at H ⊢
  exact G.2 d (by omega) H

#print axioms Bound.lane
#print axioms rise

end Near

end Torus.Projection
