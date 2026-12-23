import TorusFiveArborOrbitRayBandOccur
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}


theorem many_levels (k d:ℕ):
    ∃q:ℕ,q.Prime ∧ 17≤q ∧ ∀N:ℕ,∃p:ℕ,p.Prime ∧ q<p ∧ N<p ∧
    Squarefree (2*q*p) ∧ (2*q*p).primeFactors.card=3 ∧
    ∃M T h:ℕ,IsLeast {r|SetPeriod (2*q*p) r} M ∧
      IsLeast {r|Cutoff.Period (2*q*p) h r} M ∧
      h+d<2*q*(p+1) ∧
      IsLeast {r|Cutoff.Clip (2*q*p) (2*q*(p+1)-d-1) r} T ∧ k*T<M:=by
  obtain ⟨q,R,Q⟩:=Nat.exists_infinite_primes (17+2*k)
  have J:17≤q:=by omega
  refine ⟨q,Q,J,fun N=>?_⟩
  obtain ⟨p,a,b,X,V,E⟩:=spaced Q J d N
  have P:=E.prime
  have :=E.large
  have U:=three_primes Q J P (by omega)
  have L:=E.loss
  have B:=E.starts
  have W:=power_least P Q J E.large E.low E.hi E.W E.Z E.high E.room
  exact ⟨p,P,by omega,X,U.1,U.2,ceiling q p a b,p^2*upperLevel q p b,2*q*q^b,
    W.1,E.level.1,by omega,(E.clip_mid (by omega) (by omega)).1,E.strong_gap (by omega)⟩

theorem EdgeData.first_global (E:EdgeData q p a b):
    IsLeast {n|0<n ∧ tau (2*q*p) n=4*q*p} (2*q^2*p^2) ∧
    IsLeast {r|Cutoff.Period (2*q*p) (4*q*p) r} (2*q^2*p^2):=by
  have P:=E.prime
  have :=E.big
  have :=E.large
  have H (n:ℕ) (hn:0<n):tau (2*q*p) n=4*q*p ↔ 2*q^2*p^2∣n:=by
    rw [show 4*q*p=2*(2*q*p) by ring]
    exact Cutoff.max_three E.qprime (by omega) P (by omega) hn
  have F (n:ℕ) (hn:0<n):4*q*p≤tau (2*q*p) n ↔ 2*q^2*p^2∣n:=by
    rw [←H _ hn]
    have :=tau_bound (2*q*p) n
    rw [show 2*(2*q*p)=4*q*p by ring] at this
    omega
  have W:0<2*q^2*p^2:=by have :=P.pos;positivity
  refine ⟨⟨⟨W,(H _ W).mpr dvd_rfl⟩,fun n h=>Nat.le_of_dvd h.1 ((H n h.1).mp h.2)⟩,
    ⟨⟨W,fun n hn=>?_⟩,fun r h=>?_⟩⟩
  · rw [F _ (by omega),F _ hn]
    exact (Nat.dvd_add_iff_left dvd_rfl).symm
  have B:=(h.2 _ W).mpr ((F _ W).mpr dvd_rfl)
  exact Nat.le_of_dvd h.1 ((Nat.dvd_add_iff_right dvd_rfl).mpr
    ((F _ (Nat.add_pos_left W _)).mp B))


end Torus.Duplex.Ridge.Palette
