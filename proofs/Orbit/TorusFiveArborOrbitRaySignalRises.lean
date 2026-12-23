import TorusFiveArborOrbitRaySignalCanonical
namespace Torus.Indicator
open Finset
variable {a b d m n k p q t j r l h s u v T:ℕ}


/-- A local test using only values at the given width. -/
def Rises (m n:ℕ):Prop:=∀q∈m.primeFactors,tau m n<tau m (n*q)

def Boundary (m n:ℕ):Prop:=¬Saturated m n ∧ ∀q∈m.primeFactors,Saturated m (n*q)

theorem clean_mul (hm:0<m) (hn:0<n) (Q:q.Prime) (C:m.Coprime q):
    tau m (n*q)=tau m n:=by
  let k:=n.factorization q
  let s:=ordCompl[q] n
  have E:s*q^k=n:=Nat.div_mul_cancel (Nat.ordProj_dvd n q)
  have V:=(C.mul_left (Nat.coprime_ordCompl Q hn.ne').symm)
  have G:=Nat.ordCompl_pos q hn.ne'
  calc
    tau m (n*q)=tau m (s*q^(k+1)):=by rw [pow_succ,←mul_assoc,E]
    _=tau m s:=strip _ _ _ hm G (Nat.pow_pos Q.pos) (V.pow_right _)
    _=tau m n:=by
      have X:=strip _ _ _ hm G (Nat.pow_pos Q.pos (n:=k)) (V.pow_right _)
      rwa [E,eq_comm] at X

theorem Rises.strict (R:Rises m n) (hn:0<n):¬Saturated m n:=by
  rintro ⟨q,a,r,Q,A,F,C,E,Z⟩
  have D:q∣m:=by rw [E];exact dvd_mul_of_dvd_right (dvd_pow_self _ A.ne') _
  have K:0<m:=by rw [E];exact Nat.mul_pos F (Nat.pow_pos Q.pos)
  have U:=R q (Nat.mem_primeFactors.mpr ⟨Q,D,K.ne'⟩)
  have G:=projection Q F (Nat.mul_pos hn Q.pos) a
  rw [←E,clean_mul F hn Q C,←Z] at G
  exact U.not_ge G

theorem mono_any (hr:0<r) (hn:0<n) (hk:0<k) (D:n∣k):tau r n≤tau r k:=by
  by_cases E:r=1
  · rw [E,one_width hn,one_width hk]
  exact mono_height (by omega) hn D

theorem grow (hn:0<n) (hk:0<k) (D:n∣k)
    (F:¬Saturated m n) (G:Saturated m k):tau m n<tau m k:=by
  obtain ⟨q,a,r,Q,A,R,C,E,X⟩:=G
  have B:=projection Q R hn a
  rw [←E] at B
  have W:tau m n≠q^a*tau r n:=fun Y=>F ⟨q,a,r,Q,A,R,C,E,Y⟩
  rw [X]
  exact (lt_of_le_of_ne B W).trans_le (Nat.mul_le_mul_left _ (mono_any R hn hk D))

theorem Boundary.rises (B:Boundary m n) (hn:0<n):Rises m n:=
  fun _ G=>grow hn (Nat.mul_pos hn (Nat.mem_primeFactors.mp G).1.pos)
    (dvd_mul_right ..) B.1 (B.2 _ G)

end Torus.Indicator
