import TorusFiveArborOrderAssign
import TorusFiveArborChainInside
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

namespace Orders
variable {q J K M L:ℕ} {w:ℕ→ℤ} {g:ℕ→ℕ}

open Peaks Torus.Chain
theorem horizontal (P:Prefix p (a+1) (d+1) z) (i:F) (hx:x<p^a):
    cross a d (0:F) z i x=(p-1)*p^a:=by
  have B:cross a d (0:F) z i x=(p-1)*p^a:=by
    unfold cross
    have I (l:F) (y:ℕ) (hy:y<p^a):matchAt p d 0 (0:F)
        ((put l y:ℤ)-put i x) (z (put l y)-z (put i x)):=by
      simp only [matchAt,ZMod.val_zero,Int.natCast_zero,mul_zero,zero_mul,Int.modEq_zero_iff_dvd,
        show 0+1+d=d+1 by omega]
      exact P _ (put_lt _ hx) _ (put_lt _ hy)
    calc
      _ = ∑l:F, if l≠i then p^a else 0:=by
        apply sum_congr rfl
        intro l _
        by_cases U:l=i
        · simp [U]
        rw [ite_eq_left U]
        rw [←card_filter,filter_true_of_mem (fun y hy=>⟨U,I _ _ (mem_range.mp hy)⟩),card_range]
      _ = _:=by
        rw [←sum_filter,sum_const,smul_eq_mul]
        congr 1
        rw [show (univ.filter fun l:F=>l≠i)=univ.erase i by ext l;simp]
        simp [ZMod.card]
  exact B

theorem interior (H:Feasible p (a+2) (n+1) z) (P:Prefix p (a+2) (d+1) z)
    (N:n+1=a+2+(d+1)) (i:F):Short p (a+1) (d+1) (child z i):=by
  rw [short_iff]
  intro x hx
  have L:=top_limit H.free N.le (put_lt i hx) 0
  rw [load_step H.lip,horizontal P i hx] at L
  have:=Nat.mul_le_mul_right (p^(a+1)) (show 1≤p-1 from by have:=(prime p).two_le;omega)
  by_contra v
  have:=Nat.mul_pos (prime p).pos (Nat.pos_of_ne_zero v)
  omega

/-- On one whole input class, the output shares enough digits for the
    horizontal direction at the last available level. -/
def Horizontal (p M J D:ℕ) (z:ℕ→ℤ):Prop:=
  ∃u<p^J,∀x<p^(M-J),∀y<p^(M-J),(p:ℤ)^(J+D)∣z (u+p^J*y)-z (u+p^J*x)

omit [Fact p.Prime] in
theorem initial (P:Prefix p M D z):Horizontal p M 0 D z:=by
  exact ⟨0,by simp,by simpa only [Prefix,Nat.sub_zero,pow_zero,one_mul,zero_add] using P⟩

theorem Horizontal.long (T:Horizontal p M J D z) (U:J<M):¬Short p M D z:=by
  obtain ⟨u,hu,R⟩:=T
  have A:1<p^(M-J):=Nat.one_lt_pow (by omega) (prime p).one_lt
  have L (x:ℕ) (h:x<p^(M-J)):u+p^J*x<p^M:=by
    have B:p^M=p^J*p^(M-J):=by rw [←pow_add,Nat.add_sub_of_le U.le]
    rw [B,add_comm]
    exact lt_of_lt_of_le (Nat.add_lt_add_left hu _) (by
      rw [←Nat.mul_succ]
      exact Nat.mul_le_mul_left _ h)
  intro S
  apply S _ (L 0 (by omega)) _ (L 1 A) _ U _ (R _ (by omega:0<p^(M-J)) 1 A)
  simp only [mul_zero,add_zero,mul_one,Nat.cast_add,Nat.cast_pow,add_sub_cancel_left,Exact,
    dvd_refl,true_and,pow_succ]
  intro K
  have h:=(Int.mul_dvd_mul_iff_left (pow_ne_zero J (Int.natCast_ne_zero.mpr (prime p).ne_zero))
    (b:=(p:ℤ)) (c:=1)).mp (by simpa only [mul_one] using K)
  have := Int.ofNat_dvd.mp (show (p:ℤ)∣↑(1:ℕ) by simpa using h)
  exact (prime p).ne_one (Nat.dvd_one.mp this)

#print axioms interior
#print axioms Horizontal.long

end Orders

end Depth

end Torus.Pencil.Arbor
