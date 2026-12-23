import TorusFiveArborOrbitRayReliefScale
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}


def Compels (r p d h:ℕ):Prop :=
  ∀s:ℕ,0<s → (r*s).Coprime p →
    r*(p+1)≤tau (r*p) (s*p)+d → h∣s

theorem reduce (Q:q.Prime) (P:p.Prime) (hs:0<s) (S:s.Coprime p) (a:ℕ):
    tau (q^a*p) (s*p)=tau (q^a*p) (ordProj[q] s*p):=by
  let t:=ordCompl[q] s
  have E:ordProj[q] s*t=s:=Nat.mul_div_cancel' (Nat.ordProj_dvd s q)
  have V:=Nat.coprime_ordCompl Q hs.ne'
  have B:p.Coprime t:=S.symm.of_dvd_right (Nat.ordCompl_dvd s q)
  have C:=(V.pow_left a).mul_left B
  have D:=(V.pow_left (s.factorization q)).mul_left B
  have X:=strip _ _ _ (Nat.mul_pos (Nat.pow_pos Q.pos) P.pos)
    (Nat.mul_pos (Nat.ordProj_pos s q) P.pos) (Nat.ordCompl_pos q hs.ne')
    (C.mul_left D)
  rwa [mul_right_comm _ p t,E] at X

theorem shrunk (hr:0<r) (hp:0<p) (hs:0<s) (D:m∣r) (hm:0<m)
    (T:r*(p+1)≤tau (r*p) (s*p)+d):
    m*(p+1)≤tau (m*p) (s*p)+d/(r/m):=by
  have Y:0<r/m:=Nat.div_pos (Nat.le_of_dvd hr D) hm
  have E:=Nat.div_mul_cancel D
  have W:=tau_mul_upper (Nat.mul_pos hm hp) (Nat.mul_pos hs hp) Y
  rw [mul_comm (m*p),←mul_assoc,E] at W
  have V:r/m*(m*(p+1))≤r/m*tau (m*p) (s*p)+d:=by
    rw [←mul_assoc,E]
    omega
  have H:r/m*(m*(p+1)-tau (m*p) (s*p))≤d:=by
    rw [Nat.mul_sub]
    omega
  rw [mul_comm] at H
  have L:=(Nat.le_div_iff_mul_le Y).mpr H
  omega
end Torus.High
