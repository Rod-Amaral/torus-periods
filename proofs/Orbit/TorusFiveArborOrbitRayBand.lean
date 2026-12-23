import TorusFiveArborOrbitRayThreePrimes
namespace Torus.Cutoff
open Finset
variable {a b d m n k p q t j r l h:ℕ}


/-- The superlevel indicator on every positive height. -/
def Period (m h r:ℕ):Prop :=
  0<r ∧ ∀n,0<n → (h≤tau m (n+r) ↔ h≤tau m n)

theorem of_period (H:IsPeriod m r) (h:ℕ):Period m h r:=
  ⟨H.1,fun n hn=>by rw [H.2 n hn]⟩

theorem Period.shift (H:Period m h r) (hn:0<n) (a:ℕ):
    h≤tau m (n+r*a) ↔ h≤tau m n:=by
  induction a with
  | zero=>simp
  | succ a ih=>
    rw [Nat.mul_succ,←Nat.add_assoc,H.2 _ (Nat.add_pos_left hn _),ih]

theorem Period.descend (H:Period m h r) (hm:1<m) (hn:0<n) (hk:0<k)
    (E:n.gcd r ∣ k) (B:h≤tau m n):h≤tau m k:=by
  obtain ⟨x,hx,he⟩:=Nat.chineseRemainder' (n:=n) (m:=r)
    (show 0 ≡ k [MOD n.gcd r] from (Nat.modEq_zero_iff_dvd.mpr E).symm)
  have Y:k ≡ x + k*n*r [MOD r]:=Nat.modEq_add_mul_modulus_iff.mpr he.symm
  have K:k≤x+k*n*r:=by
    have :=H.1
    exact (Nat.le_mul_of_pos_right k hn).trans ((Nat.le_mul_of_pos_right _ this).trans
      (Nat.le_add_left _ _))
  obtain ⟨a,ha⟩:=(Nat.modEq_iff_dvd' K).mp Y
  have V:n∣x+k*n*r:=
    Nat.dvd_add (Nat.modEq_zero_iff_dvd.mp hx) (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
  rw [show x+k*n*r=k+r*a by omega] at V
  exact (H.shift hk a).mp (B.trans (mono_height hm hn V))

theorem Period.gcd_iff (H:Period m h r) (hm:1<m) (hn:0<n):
    h≤tau m n ↔ h≤tau m (n.gcd r):=
  ⟨H.descend hm hn (Nat.gcd_pos_of_pos_left _ hn) dvd_rfl,
    fun B=>B.trans (mono_height hm (Nat.gcd_pos_of_pos_left _ hn) (Nat.gcd_dvd_left _ _))⟩

theorem Period.cross (H:Period m h r) (hm:1<m) (hn:0<n) (Q:q.Prime)
    (F:tau m n<h) (B:h≤tau m (n*q)):n.factorization q<r.factorization q:=by
  by_contra! L
  have V:=Nat.mul_pos hn Q.pos
  apply F.not_ge (H.descend hm V hn _ B)
  apply (Nat.factorization_le_iff_dvd (Nat.gcd_pos_of_pos_left _ V).ne' hn.ne').mp
  intro i
  rw [Nat.factorization_gcd V.ne' H.1.ne',Finsupp.inf_apply]
  by_cases W:i=q
  · subst i;exact inf_le_of_right_le L
  have Y:q.factorization i=0:=by
    by_cases D:i.Prime
    · exact Nat.factorization_eq_zero_of_not_dvd
        (fun v=>W ((Nat.prime_dvd_prime_iff_eq D Q).mp v))
    exact Nat.factorization_eq_zero_of_not_prime _ D
  rw [Nat.factorization_mul hn.ne' Q.ne_zero,add_apply,Y,add_zero]
  exact inf_le_left

end Torus.Cutoff
