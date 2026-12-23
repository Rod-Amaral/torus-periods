import TorusFiveArborCrossProduct
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Crossing
variable {u v w g h:ℤ→ℤ} {α β γ:ℤ} {i j l:ι} {S T:Finset ι} {q e:ℕ}

open Genuine
open scoped Nat

def relevant (m p:ℕ):Prop:=p=2 → 4∣m

def PairLimit (m d:ℕ):Prop:=
  ∀p q:ℕ,p.Prime → q.Prime → p∣m → q∣m → p≠q →
    relevant m p → relevant m q → d<loss p+loss q+2

theorem PairLimit.lower (B:PairLimit m d) (D:r∣m):PairLimit r d:=
  fun p q P Q U V N F G=>B p q P Q (U.trans D) (V.trans D) N
    (fun E=>(F E).trans D) (fun E=>(G E).trans D)

theorem power_if (hp:p.Prime) (ha:0<a) (D:p^a∣m) (d:ℕ):
    Safe (p^a) 2 (if relevant m p then loss p else d):=by
  split
  · exact at_power_loss hp _
  next H=>
    unfold relevant at H
    push Not at H
    obtain ⟨rfl,U⟩:=H
    have B:a=1:=by
      by_contra V
      exact U ((pow_dvd_pow 2 (by omega:2≤a)).trans D)
    rw [B,pow_one]
    exact (binary 2 d).safe (by decide)

theorem divide (hp:p.Prime) (hq:q.Prime) (N:p≠q) (ha:0<a) (hb:0<b) (hr:0<r)
    (C:r.Coprime (p^a)) (D:r.Coprime (q^b))
    (B:PairLimit (r*(p^a*q^b)) d)
    (A:Secure (r*p^a) d) (E:Secure (r*q^b) d):
    Secure (r*(p^a*q^b)) d:=by
  have P:p^a∣r*(p^a*q^b):=(dvd_mul_right _ _).trans (dvd_mul_left _ _)
  have Q:q^b∣r*(p^a*q^b):=(dvd_mul_left _ _).trans (dvd_mul_left _ _)
  have T:=((Nat.coprime_primes hp hq).mpr N).pow_left a |>.pow_right b
  apply product hp hq hr C D T (power_if hp ha P d) (power_if hq hb Q d) _ A E
  have L:=B p q hp hq ((dvd_pow_self _ ha.ne').trans P) ((dvd_pow_self _ hb.ne').trans Q) N
  split_ifs with X Y <;>first|exact L X Y|omega

theorem cut_pair (hm:0<m) (P:p.Prime) (Q:q.Prime) (K:p∣m) (L:q∣m) (N:p≠q):
    ∃a b r:ℕ,0<a ∧ 0<b ∧ 0<r ∧ r.Coprime (p^a) ∧ r.Coprime (q^b) ∧ r*(p^a*q^b)=m:=by
  let s:=ordCompl[p] m
  let a:=m.factorization p
  have T:s*p^a=m:=Nat.div_mul_cancel (Nat.ordProj_dvd m p)
  have M:s.Coprime (p^a):=(Nat.coprime_ordCompl P hm.ne').symm.pow_right a
  have U:q∣s:=by
    rw [←T] at L
    exact (Q.dvd_mul.mp L).resolve_right (fun D=>N ((Nat.prime_dvd_prime_iff_eq Q P).mp
      (Q.dvd_of_dvd_pow D)).symm)
  have S:0<s:=Nat.ordCompl_pos p hm.ne'
  let r:=ordCompl[q] s
  let b:=s.factorization q
  have W:r*q^b=s:=Nat.div_mul_cancel (Nat.ordProj_dvd s q)
  refine ⟨a,b,r,P.factorization_pos_of_dvd hm.ne' K,Q.factorization_pos_of_dvd S.ne' U,
    Nat.ordCompl_pos q S.ne',M.of_dvd (Nat.ordCompl_dvd s q) (dvd_refl _),
    (Nat.coprime_ordCompl Q S.ne').symm.pow_right b,?_⟩
  rw [mul_comm (p^a),←mul_assoc,W,T]

end Crossing

end Torus.Projection.Energy.Fill
