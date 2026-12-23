import TorusFiveArborOrbitRayTwinExact
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}

variable {b₀ b₁ u₀ v₀ w₀ h₀ t₀ x₀ y₀ z₀ k₀ D A K:ℕ} {S:Finset ℕ}

open Duplex


open Duplex.Partial

def Stable (p a b:ℕ):Prop :=
  exactFormula (6*p)=18*2^a*3^b*p^2 ∧
  peak p=(if p+1≤3^b then 18 else 9)*2^a*3^b

theorem twin_stable (P:p.Prime) (M:Duplex.lo p=a)
    (W:129*(3*(p+1)-2*2^a-1)+257≤p)
    (Y:129*shortage b p+257≤p)
    (T:2^a+2*3^b<4*(p+1-shortage b p)):
    Stable p a b:=by
  unfold Stable
  by_cases X:p+1≤3^b
  · have R:mid p=b:=power_level Nat.prime_three X (by omega)
    have Q:2^Duplex.lo p+2*3^mid p<4*(p+1):=by rw [M,R];omega
    have H:=spring_formula P W (by rw [M];omega) (Or.inl Q)
    have G:¬Corner p:=by
      intro h
      have V:tau (6*p) (2^Duplex.lo p*3^(mid p+1)*p)=6*(p+1):=h
      have :=six_linear (a:=Duplex.lo p) (b:=mid p) (d:=0) P (by omega) (by omega)
      omega
    rw [H,peak,ite_eq_right G,baseHeight,R,M,ite_eq_left X]
    constructor <;> ring
  have E:2*(p+1)≤3*3^b:=by unfold shortage Trit.limit at Y;omega
  have H:=twin_formula P W (by rw [M];omega) Y (by omega) E (Or.inl (by rw [M];exact T))
  obtain ⟨R,J⟩:=middle (by omega:3^b<p+1) E
  have G:=corner P (by omega) (by have :=west_bound p;omega)
  rw [H,peak,ite_eq_left G,baseHeight,R,M,ite_eq_right X]
  constructor <;> ring

theorem Stable.true_period (P:p.Prime) (H:Stable p a b):
    IsLeast {r|SetPeriod (6*p) r} (18*2^a*3^b*p^2):=by
  rw [←H.1]
  exact (all_widths _ (by have :=P.pos;omega:1<6*p)).1

theorem Stable.peak_period (P:p.Prime) (W:41≤p) (H:Stable p a b):
    IsLeast {r:ℕ|0<r∧PeakPeriod p r} ((if p+1≤3^b then 18 else 9)*2^a*3^b):=by
  rw [←H.2]
  exact peak_least P W

end Torus.High
