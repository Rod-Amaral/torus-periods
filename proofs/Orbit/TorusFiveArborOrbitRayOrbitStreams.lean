import TorusFiveArborOrbitRayOrbitInterval
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}

variable {b₀ b₁ u₀ v₀ w₀ h₀ t₀ x₀ y₀ z₀ k₀ D A K:ℕ} {S:Finset ℕ}


theorem late_stream (R:2≤r) (Y:2<y) (Q:Vulnerable r q) (L:close 1 y (q^(j+1))):
    ∃N:ℕ,∀z:ℕ,N<z → ∀i:ℕ,close (32*y) z (q^i) →
      ∃u v l:ℕ,Obstruction r y z (q^(j+1)) u v l:=by
  obtain ⟨N,F⟩:=many_fail R Y Q
  refine ⟨2*q^N+8*r,fun z H i B=>?_⟩
  have K:N<j+i:=by
    by_contra! h
    have V:=B.weaken (show 1≤32*y by omega)
    have D:=Nat.pow_le_pow_right Q.1.pos (show i≤N by omega)
    unfold close at V
    omega
  have E:close (32*y) (q^(j+i+1)) (q^(j+1)*z):=by
    rw [show j+i+1=j+1+i by omega,pow_add]
    exact close.scale ⟨B.2,B.1⟩ _
  obtain ⟨A,p,d,P,D,J,X,V,M,W,I⟩:=F _ K
  exact obstruction R Y (by omega) Q.1 Q.2.1 L E W J D P X V M I

theorem simultaneous_streams (R:2≤r) (F:∀q∈S,Vulnerable r q):
    ∃y z:ℕ,0<z ∧ ∃j:ℕ→ℕ,∀q∈S,∃u v l:ℕ,Obstruction r y z (q^(j q+1)) u v l:=by
  have U:∀q∈S,q.Prime:=fun q X=>(F q X).1
  obtain ⟨y,Y,j,L⟩:=scales U
  choose! m B using fun q h=>late_stream R Y (F q h) (L q h)
  obtain ⟨z,Z,G⟩:=tandem U (by omega:0<32*y) (S.sup m)
  refine ⟨y,z,by omega,j,fun q H=>?_⟩
  obtain ⟨i,E⟩:=G q H
  exact B q H z ((le_sup H).trans_lt Z) i E

theorem few_vulnerable (R:2≤r) (F:∀q∈S,Vulnerable r q):
    S.card≤(guard r).divisors.card:=by
  obtain ⟨y,z,Z,j,H⟩:=simultaneous_streams R F
  choose! u v l U using H
  apply card_le_card_of_injOn l (fun q h=>(U q h).2.1)
  intro x X w W L
  by_contra D
  have B:¬x∣w^(j w+1):=(F x X).1.coprime_iff_not_dvd.mp
    (((Nat.coprime_primes (F x X).1 (F w W).1).mpr D).pow_right _)
  have E:x^(j x+1)≠w^(j w+1):=by
    intro A
    exact B (by rw [←A];exact dvd_pow_self _ (by omega))
  exact compatible R Z E (U x X) (U w W) L
end Torus.High
