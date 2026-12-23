import TorusFiveArborOrbitRaySpring
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}

variable {b₀ b₁ u₀ v₀ w₀ h₀ t₀ x₀ y₀ z₀ k₀ D A K:ℕ} {S:Finset ℕ}

open Duplex


theorem spring_exact (P:p.Prime) (W:129*d+257≤p) (B:3^mid p≤2*(p+1))
    (L:3*(p+1)≤2*2^Duplex.lo p+d+1) (no:¬ Corner p):
    exactFormula (6*p)=baseHeight p*6*p^2:=by
  rcases no_corner P (by omega) no with E|G
  · exact E
  have E:2^(Duplex.lo p+2)∣exactFormula (6*p):=⟨3^(mid p+1)*3*p^2,by rw [G,baseHeight];ring⟩
  have H:=(Nat.prime_two.pow_dvd_iff_le_factorization (formula_period _ (by omega:1<6*p)).1.1.1.ne').mp E
  have :=double_stage P W B L
  omega

theorem spring_formula (P:p.Prime) (W:129*d+257≤p)
    (L:3*(p+1)≤2*2^Duplex.lo p+d+1)
    (U:2^Duplex.lo p+2*3^mid p<4*(p+1) ∨ 9*2^Duplex.lo p+13*3^mid p<30*(p+1)):
    exactFormula (6*p)=baseHeight p*6*p^2:=by
  have M:p+1≤2^Duplex.lo p:=Nat.le_pow_clog Nat.prime_two.one_lt _
  apply spring_exact P W (by omega) L
  intro h
  have V:tau (6*p) (2^Duplex.lo p*3^(mid p+1)*p)=6*(p+1):=h
  have :=six_linear (a:=Duplex.lo p) (b:=mid p) (d:=0) P (by omega) (by omega)
  omega

theorem spring_set (P:p.Prime) (W:129*d+257≤p)
    (L:3*(p+1)≤2*2^Duplex.lo p+d+1)
    (U:2^Duplex.lo p+2*3^mid p<4*(p+1) ∨ 9*2^Duplex.lo p+13*3^mid p<30*(p+1)):
    IsLeast {r|SetPeriod (6*p) r} (baseHeight p*6*p^2):=by
  rw [←spring_formula P W L U]
  exact (all_widths _ (by omega:1<6*p)).1

end Torus.High
