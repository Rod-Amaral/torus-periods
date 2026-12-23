import TorusFiveArborLevelFrontPick
namespace Torus.Pencil.Trio.Gain.Front
open Finset Torus.Tree Torus.Square Torus.Pencil.Arbor.Depth
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

theorem Low.tie (H:Low b z) (hx:x<3^2)
    (F:4≤part 2 0 (child z i) x+part 2 1 (child z i) x)
    (N:r≠0):
    peak 3 2 r z (put i x)=cross 2 2 r z i x+3*peak 2 2 r (child z i) x:=by
  have U:=H.early _ (put_lt i hx)
  have V:=partChild H.good.lip i 2 0 x
  have W:=partChild H.good.lip i 2 1 x
  have G:3*gap 2 2 r (child z i) x≤gap 3 2 r z (put i x):=gap_branch H.good.lip i 2 2 x r
  norm_num at V W
  unfold start at U
  have eq:part 3 2 z (put i x)=0:=by omega
  unfold part at eq
  rw [peak,peak,load_step H.good.lip]
  rcases cases3 r with rfl|rfl|rfl
  · contradiction
  · omega
  omega

theorem matchFront (H:Low b z) (r i j k l u v:T):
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

theorem crossFront (H:Low b z) (E:color (child z i) j k=c) (r:T):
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
      D,ne_eq,not_false_eq_true,true_and,matchFront H,E]
  rw [F (i+1) (by simp),F (i-1) (by simp),charge]
  simp [sub_eq_add_neg]

theorem chargeFront (H:Low b z) (P:0<counts z i c) (r:T):
    charge (counts z) i c r≤high z r:=by
  obtain ⟨j,k,E⟩:=occupied P
  have X:=put_lt i (pos_in j k)
  rw [high,←peak_eq X (by decide) (H.two _ (by decide) _ X),peak,load_step H.good.lip,
    crossFront H E]
  omega

theorem exactFront (H:Low b z) (E:color (child z i) j k=c)
    (F:4≤part 2 0 (child z i) (put j k.val)+part 2 1 (child z i) (put j k.val)) (N:r≠0):
    high z r=charge (counts z) i c r+3*pile (child z i) c r:=by
  have X:=put_lt i (pos_in j k)
  rw [high,←peak_eq X (by decide) (H.two _ (by decide) _ X),H.tie (pos_in j k) F N,
    crossFront H E,pile_at (H.row i) E]
  rfl

theorem noLow (H:Low b z):False:=by
  choose g V R W using fun i=>pickEarly (H.row i)
  have exactAt (i:T) {r:T} (N:r≠0):
      high z r=charge (counts z) i (g i) r+3*pile (child z i) (g i) r:=by
    obtain ⟨j,k,E,L⟩:=W i
    exact exactFront H E L N
  have U (r:T) (N:r≠0):agree (counts z) g r:=by
    intro i
    have X:=exactAt i N
    have Y:=exactAt 0 N
    omega
  have P (r:T) (N:r≠0):possible (counts z) g r (high z r):=by
    intro i
    refine ⟨fun _ h=>chargeFront H h r,?_⟩
    have X:=exactAt i N
    unfold counts at X ⊢
    rcases R i with D|D
    · rw [ite_eq_left D.1]
      omega
    rw [ite_eq_right D.1]
    have:=D.2 r N
    omega
  have B (r:T) (N:r≠0):high z r<10:=Nat.lt_succ_iff.mpr
    (peak_le (a:=2) H.good (by decide:0<3^3) 2 N)
  obtain ⟨E,I,J⟩:=blocks (counts z) g V (U 1 (by decide)) (U 2 (by decide))
    ⟨_,B 1 (by decide)⟩ (P 1 (by decide)) ⟨_,B 2 (by decide)⟩ (P 2 (by decide))
  rcases R 0 with D|D
  · apply D.2
    have X:=exactAt 0 (by decide:(1:T)≠0)
    have Y:=exactAt 0 (by decide:(2:T)≠0)
    dsimp only at I J
    constructor <;> omega
  exact D.1 E

#print axioms noLow

end Torus.Pencil.Trio.Gain.Front
