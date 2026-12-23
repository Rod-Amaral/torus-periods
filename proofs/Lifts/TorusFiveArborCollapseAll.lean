import TorusFiveArborCollapseProduct
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Crossing
variable {u v w g h:ℤ→ℤ} {α β γ:ℤ} {i j l:ι} {S T:Finset ι} {q e:ℕ}

open Genuine

namespace Collapse

open Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.PrimeBudget
variable {h j₀ k₀:ℕ}

def PairRoom (m n d:ℕ):Prop:=
  ∀p q a b r:ℕ,p.Prime → q.Prime → p≠q → 0<a → 0<b →
    r.Coprime (p^a) → r.Coprime (q^b) → r*(p^a*q^b)=m →
    d<allowance n d p a+allowance n d q b

theorem PairRoom.lower (B:PairRoom (m*k) n d) (C:m.Coprime k):PairRoom m n d:=by
  intro p q a b r hp hq N U W R S E
  subst m
  have K:=C.symm
  have P:=K.of_dvd (dvd_refl k) ((dvd_mul_right (p^a) (q^b)).trans (dvd_mul_left _ r))
  have Q:=K.of_dvd (dvd_refl k) ((dvd_mul_left (q^b) (p^a)).trans (dvd_mul_left _ r))
  exact B p q a b (r*k) hp hq N U W (R.mul_left P) (S.mul_left Q) (by ring)

theorem all_widths (hm:0<m) (hn:0<n) (A:Within m d) (B:PairRoom m n d):Protected m n d:=by
  induction m using Nat.strongRecOn with
  | ind m ih=>
    by_cases D:Sparse m d
    · exact fun _ _=>(restore_all hm A D).secure hm _ _ _ hn
    unfold Sparse at D
    push Not at D
    obtain ⟨p,q,P,Q,K,L,_,_,N⟩:=D
    obtain ⟨a,b,r,U,Y,R,C,F,W⟩:=cut_pair hm P Q K L N
    subst m
    have X:=((Nat.coprime_primes P Q).mpr N).pow_left a |>.pow_right b
    have M:=Nat.mul_pos R (Nat.pow_pos P.pos (n:=a))
    have Z:=Nat.mul_pos R (Nat.pow_pos Q.pos (n:=b))
    have G:r*p^a<r*(p^a*q^b):=by
      rw [←mul_assoc]
      exact lt_mul_of_one_lt_right M (one_lt_pow₀ Q.one_lt Y.ne')
    have I:r*q^b<r*(p^a*q^b):=by
      rw [mul_comm (p^a),←mul_assoc]
      exact lt_mul_of_one_lt_right Z (one_lt_pow₀ P.one_lt U.ne')
    have D:=A p P a U (r*q^b) (by ring)
      ((C.mul_left X.symm).of_dvd (dvd_refl _) (dvd_pow_self _ U.ne'))
    have E:=A q Q b Y (r*p^a) (by ring)
      ((F.mul_left X).of_dvd (dvd_refl _) (dvd_pow_self _ Y.ne'))
    apply product P Q U Y R hn C F X D E (B p q a b r P Q N U Y C F rfl)
    · apply ih _ G M
      · exact Within.lower (by rwa [mul_assoc]) (F.mul_left X)
      exact PairRoom.lower (by rwa [mul_assoc]) (F.mul_left X)
    apply ih _ I Z
    · exact Within.lower (by rwa [mul_assoc,mul_comm (q^b)]) (C.mul_left X.symm)
    exact PairRoom.lower (by rwa [mul_assoc,mul_comm (q^b)]) (C.mul_left X.symm)

theorem two_powers (hp:p.Prime) (hq:q.Prime) (N:p≠q) (ha:0<a) (hb:0<b)
    (hn:0<n) (P:p^a=2 ∨ d<edge p a) (Q:q^b=2 ∨ d<edge q b)
    (L:d<allowance n d p a+allowance n d q b):Protected (p^a*q^b) n d:=by
  have X:=((Nat.coprime_primes hp hq).mpr N).pow_left a |>.pow_right b
  have M:Protected (p^a) n d:=fun _ _=>
    (guaranteed hp ha P).secure (Nat.pow_pos hp.pos) _ _ _ hn
  have Z:Protected (q^b) n d:=fun _ _=>
    (guaranteed hq hb Q).secure (Nat.pow_pos hq.pos) _ _ _ hn
  simpa only [one_mul] using product hp hq ha hb (by decide:0<1) hn (Nat.coprime_one_left _)
    (Nat.coprime_one_left _) X P Q L (by simpa) (by simpa)

end Collapse


end Crossing

end Torus.Projection.Energy.Fill
