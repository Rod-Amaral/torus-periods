import TorusFiveWarpRange
namespace Torus.Refine.Warp
open Digits Interleave
variable {a b d m n k p q t j r l x y z:ℕ} {u v w:ℤ}

def level (m:ℕ):=Nat.clog 2 (Nat.clog 2 m)

theorem power (hm:1<m) : tau m (m^total (level m))=2*m:=by
  have t:=Nat.le_pow_clog (by decide:1<2) m
  have u:=Nat.le_pow_clog (by decide:1<2) (Nat.clog 2 m)
  exact below (by omega) (t.trans (Nat.pow_le_pow_right (by decide) u))

theorem all_widths (hm:1<m) (hn:0<n) (dv:m^total (level m)∣n) : HasSet m n (2*m):=by
  have e:tau m n=2*m:=le_antisymm (tau_bound _ _) ((power hm).ge.trans
    (mono_height hm (Nat.pow_pos (by omega)) dv))
  exact e ▸ (tau_isGreatest hm hn).1

theorem first (hm:1<m) :
    Distribution.firstFull m ≤ m^total (level m):=by
  have pos:=Nat.pow_pos (by omega:0<m) (n:=total (level m))
  exact (Distribution.first_least hm).2 ⟨pos,all_widths hm pos dvd_rfl⟩

theorem narrow (g:100≤l) : (2*width (steps l)+1)^2≤16*l:=by
  have f:4*steps l+3≤2*l+11:=by unfold steps;omega
  let c:=Nat.sqrt (4*steps l+3)
  have w:c*c≤2*l+11:=(Nat.sqrt_le _).trans f
  change (2*(c+1)+1)^2≤16*l
  nlinarith only [w,g,sq_nonneg ((c:ℤ)-3)]

theorem asymptotic (hd:0<d) (lo:100*d^2≤l) : d*total l≤(d+1)*l:=by
  have g:100≤l:=by nlinarith
  have u:=narrow g
  have a:=Nat.mul_le_mul u lo
  have y:d*(2*width (steps l)+1)≤l:=by
    by_contra! h
    nlinarith only [a,Nat.pow_le_pow_left (show l+1≤d*(2*width (steps l)+1) from h) 2,
      Nat.zero_le l, sq_nonneg l]
  have ll:Nat.clog 2 (width (steps l))≤width (steps l):=
    (Nat.clog_le_iff_le_pow (by decide)).mpr Nat.lt_two_pow_self.le
  have t:total l≤l+(2*width (steps l)+1):=by unfold total fast time remaining;omega
  nlinarith only [Nat.mul_le_mul_left d t,y]

theorem samples : total 6=12 ∧ total 12=19 ∧ total 16=23 ∧ total 32=41 ∧
    total 64=75 ∧ total 100=114 ∧ total 1000=1043:=by decide +kernel

#print axioms all_widths
#print axioms first
#print axioms asymptotic
#print axioms samples
end Torus.Refine.Warp
