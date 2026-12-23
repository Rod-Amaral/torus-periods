import TorusFiveArborCrossCut
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Crossing
variable {u v w g h:ℤ→ℤ} {α β γ:ℤ} {i j l:ι} {S T:Finset ι} {q e:ℕ}

open Genuine

theorem secure (hm:0<m) (A:Within m d) (B:PairLimit m d):Secure m d:=by
  induction m using Nat.strongRecOn with
  | ind m ih=>
    by_cases D:Sparse m d
    · exact (restore_all hm A D).secure hm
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
    apply divide P Q N U Y R C F B
    · apply ih _ G M
      · exact Within.lower (by rwa [mul_assoc]) (F.mul_left X)
      exact B.lower (by rw [←mul_assoc];exact dvd_mul_right _ _)
    apply ih _ I Z
    · exact Within.lower (by rwa [mul_assoc,mul_comm (q^b)]) (C.mul_left X.symm)
    exact B.lower (by rw [mul_comm (p^a),←mul_assoc];exact dvd_mul_right _ _)

theorem no_joint (hm:0<m) (A:Within m d) (B:PairLimit m d)
    (hn:0<n) (H:Cap m n f) (J:2*m≤V.card+d) (L:S⊆V) (T:Joint m f S):S.card≤2:=by
  obtain ⟨u,U,Y⟩:=T.interpolate hm
  have E:pick m u f S⊆pick m u f V:=filter_subset_filter _ L
  rw [Y] at E
  exact (card_le_card E).trans (secure hm A B _ _ _ hn H V J _ U)

theorem width675:Secure 675 5:=by
  exact mixed (p:=3) (q:=5) (a:=3) (b:=2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem width4725:Secure 4725 5:=by
  have K:Secure (27*25) 5:=width675
  exact product (p:=3) (q:=7) (a:=3) (b:=1) (r:=25) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (at_power_loss (by decide:Nat.Prime 3) 3)
    (at_power_loss (by decide:Nat.Prime 7) 1) (by decide) K
    (mixed (p:=5) (q:=7) (a:=2) (b:=1) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide))

end Crossing

end Torus.Projection.Energy.Fill
