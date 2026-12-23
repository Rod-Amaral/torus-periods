import TorusFiveArborFifthTie
namespace Torus.Pencil.Trio.Reach
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

open Torus.Pencil.Trio.Gain
variable {h m:ZMod 3} {p q:ℤ} {W:ℕ→ℤ}

namespace Fifth
open Torus.Pencil.Arbor Torus.Pencil.Fuse.Arbor

def laterSum (b n d:ℕ) (z:ℕ→ℤ) (i:T) (x:ℕ):ℕ:=
  ∑ w∈Allowed 3 (b+1),cross n (w.1+d) w.2 z i x

def future (b:ℕ) (z:ℕ→ℤ) (i l:T) (x y d:ℕ):ℕ:=
  ∑ w∈Allowed 3 (b+1),if l≠i ∧ matchAt 3 (w.1+d) 0 w.2 ((put l y:ℤ)-put i x)
    (z (put l y)-z (put i x)) then 1 else 0

theorem future_pos (N:l≠i) (E:z (put i x)≡z (put l y) [ZMOD (3:ℤ)^d]):
    1≤future b z i l x y d:=by
  obtain ⟨m,M⟩:=Int.modEq_iff_dvd.mp E
  have P:Exact 3 0 ((put l y:ℤ)-put i x):=by
    rw [Exact,pow_zero,pow_one]
    refine ⟨one_dvd _,?_⟩
    rw [←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff _ _ 3]
    simp only [Int.cast_natCast,put_cast]
    exact N.symm
  obtain ⟨⟨a,r⟩,A,L⟩:=some_class P (show (3:ℤ)^0∣m by simp) b
  have F:matchAt 3 (a+d) 0 r ((put l y:ℤ)-put i x) (z (put l y)-z (put i x)):=by
    change matchAt 3 a 0 r _ m at L
    rw [matchAt,M,show 0+1+(a+d)=d+(0+1+a) by omega,pow_add,add_comm a d,
      pow_add _ d a,mul_assoc _ _ (r.val:ℤ),mul_assoc]
    exact Int.ModEq.mul_left' L
  unfold future
  apply le_trans _ (single_le_sum (fun _ _=>Nat.zero_le _) A)
  exact (ite_eq_left ⟨N,F⟩).ge

theorem future_sum (b:ℕ) (z:ℕ→ℤ) (i l:T) (n d x:ℕ):
    (∑y∈range (3^n),future b z i l x y d)≤laterSum b n d z i x:=by
  unfold future laterSum cross
  rw [sum_comm]
  apply sum_le_sum
  intro w _
  apply le_trans _ (single_le_sum (fun _ _=>Nat.zero_le _) (mem_univ l))
  exact le_rfl


theorem lateNine (N:l≠i) (P:∀y<3^2,z (put i x)≡z (put l y) [ZMOD (3:ℤ)^2]):
    9≤laterSum 2 2 2 z i x:=by
  apply le_trans _ (future_sum 2 z i l 2 2 x)
  exact le_trans (show 9≤∑_∈range (3^2),1 by simp)
    (sum_le_sum (fun y hy=>future_pos N (P y (mem_range.mp hy))))

abbrev subnine (z:ℕ→ℤ) (i k m:T):=trim 2 (panel z i k) m

theorem Lane.childNine (D:Lane z i k r) (m:T):Feasible 3 2 5 (subnine z i k m):=
  ((D.good.restrict m).cut (D.deeper m).Q).cut (D.deeper m).R

theorem Lane.count (D:Lane z i k r) (m:T) (hx:x<3^2) (d:ℕ) (s:T):
    load 5 (d+5) s z (pt3 i k (put m x))=cross 4 (d+5) s z i (pt3 k m x)+
      3*cross 3 (d+3) s (trim 4 z i) k (put m x)+
      9*cross 2 (d+2) s (panel z i k) m x+27*load 2 d s (subnine z i k m) x:=by
  rw [pt3,pt3,D.flow (put_lt k (put_lt m hx)) (d+3),load_step D.first.lip,
    shift_load (Lip.sub D.first.lip k) D.quiet (d+2) s (put_lt m hx)]
  have L:=(D.deeper m).flow hx d s
  unfold panel reduced at L
  rw [L]
  unfold subnine panel reduced
  ring

#print axioms lateNine
#print axioms Lane.count

end Fifth

end Torus.Pencil.Trio.Reach
