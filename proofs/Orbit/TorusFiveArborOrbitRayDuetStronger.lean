import TorusFiveArborOrbitRayDuetMany
namespace Torus.Duplex.Doubled
open Digits Ovals Mix Finset
open scoped Classical
variable {a b d c r m n t p:ℕ}

open Torus.High Ridge Ridge.Palette
variable {K N M y x:ℕ}


theorem balance (D:1000000≤17*y-K)
    (X:x=y-4*(17*y-K)/133) (G:x<p)
    (E:1000000*(p-x)≤17*y-K):
    K<17*(p+1) ∧ p+1≤y ∧ 16*K+259*(y-(p+1))<16*(17*(p+1)) ∧
    17*(p+1)≤K+(16*(y-(p+1))+6*((y-(p+1))/16)):=by omega

theorem window_data (W:Window 17 d (2^(a+1)) (17^b))
    (D:1000000≤17*17^b-2^(a+1)) (P:p.Prime)
    (X:x=17^b-4*(17*17^b-2^(a+1))/133)
    (G:x<p) (V:1000000*d*(p-x)≤x):
    SeamData 17 p a b ∧ 16*2^(a+1)+259*(17^b-(p+1))<16*(17*(p+1)) ∧
      17*(p+1)≤2^(a+1)+(16*(17^b-(p+1))+6*((17^b-(p+1))/16)):=by
  have B:=W.close.2
  have C:=W.lower
  have A:=W.level
  have Y:1000000*(p-x)≤17*17^b-2^(a+1):=by
    apply Nat.le_of_mul_le_mul_left _ (show 0<d by omega)
    rw [mul_left_comm d 1000000,←mul_assoc 1000000]
    omega
  obtain ⟨H,J,U,Z⟩:=balance D X G Y
  exact ⟨W.profile (by decide) P H J,U,Z⟩

theorem many_four (N:ℕ):
    ∃a b:ℕ,∃S:Finset ℕ,S.card=N ∧
      ∀p∈S,N<p ∧ SeamData 17 p a b ∧
        16*2^(a+1)+259*(17^b-(p+1))<16*(17*(p+1)) ∧
        17*(p+1)≤2^(a+1)+(16*(17^b-(p+1))+6*((17^b-(p+1))/16)) ∧
        exactFormula (2*17*p)=p^2*(2^(a+1)*17^(b+2)):=by
  obtain ⟨L,F⟩:=many_short_primes N (1000000*100000) (by decide)
  obtain ⟨a,b,G,W⟩:=tilt_windows (by decide:Nat.Prime 17) le_rfl
    (by decide:4096*17≤100000) (100000000000+100*N+100*L)
  have V:=W.lower
  have D:1000000≤17*17^b-2^(a+1):=by omega
  let x:=17^b-4*(17*17^b-2^(a+1))/133
  have M:N+L≤x:=by unfold x;omega
  obtain ⟨S,Q,R⟩:=F x (by omega)
  refine ⟨a,b,S,Q,?_⟩
  intro p h
  obtain ⟨P,J,T⟩:=R p h
  obtain ⟨Y,C,H⟩:=window_data W D P rfl J T
  exact ⟨by omega,Y,C,H,four Y H⟩

end Torus.Duplex.Doubled
