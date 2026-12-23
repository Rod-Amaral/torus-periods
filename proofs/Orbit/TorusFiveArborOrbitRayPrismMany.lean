import TorusFiveArborOrbitRayPrismWindow
namespace Torus.Duplex.Reflection
open Digits Ovals Mix Finset
open scoped Classical
variable {a b d c r m n t p q:ℕ} [Fact q.Prime]

open Torus.High Ridge Ridge.Palette
variable {K N M y x h g:ℕ}

variable {e z u v k f:ℕ}


theorem many (V:Loom.Scheme q) (CL:V.hot.card=k+2) (O:17≤q) (N:ℕ):
    ∃a b:ℕ,∃S:Finset ℕ,S.card=N ∧
      ∀p∈S,N<p ∧ SeamData q p a b ∧
        2^(a+1)+(q-1)*(q^b-(p+1))+2*k*((q^b-(p+1))/(q-1))+N<q*(p+1) ∧
        q*(p+1)≤2^(a+1)+((q-1)*(q^b-(p+1))+(2*k+2)*((q^b-(p+1))/(q-1))) ∧
        exactFormula (2*q*p)=p^2*(2^(a+1)*q^(b+2)):=by
  have Q:q.Prime:=Fact.out
  let e:=2*k
  let d:=4096*q
  have P:0<d:=by unfold d;omega
  obtain ⟨C,E,R⟩:=cadence_size e (by omega:2<q)
  obtain ⟨L,F⟩:=many_short_primes N (2*cushion q e*d*cadence q e) (by positivity)
  let Y:=N+L+cadence q e+2*cushion q e
  obtain ⟨a,b,G,W⟩:=tilt_windows Q O (d:=d) le_rfl (d*(cadence q e*Y))
  let z:=(q*q^b-2^(a+1))/cadence q e
  let x:=q^b-8*(q-1)*z
  obtain ⟨J,U,T,X⟩:=window_sizes W G
  change Y≤z at J
  change 2*(8*(q-1)*z)≤q^b at T
  have V₁:=Nat.le_mul_of_pos_left z (show 0<8*(q-1) by omega)
  unfold Y at J
  have A:N+L≤x:=by unfold x;omega
  obtain ⟨S,card,Z⟩:=F x (by omega)
  refine ⟨a,b,S,card,?_⟩
  intro p h
  obtain ⟨H,I,B⟩:=Z p h
  have D:=Loom.close_prime P E R (by omega:2*cushion q e≤z)
    ((show x≤2^(a+1) by unfold x;omega).trans U) B
  have K:q*q^b-2^(a+1)<cadence q e*(z+1):=by
    rw [mul_comm (cadence q e)]
    exact (Nat.div_lt_iff_lt_mul E).mp (Nat.lt_succ_self _)
  obtain ⟨M,top,large⟩:=crossing (by omega:2<q) (by omega:cadence q e≤z)
    (Nat.mul_div_le (q*q^b-2^(a+1)) (cadence q e)) K (by omega) D
    (by omega:p+1=x+(p-x+1))
  have J₁:=W.profile Q H (by omega) top
  refine ⟨by omega,J₁,by change _+e*_+N<_;omega,large,?_⟩
  apply Doubled.enough V (by omega) J₁ (Nat.mul_div_le _ _)
  rw [CL,show 2*(k+2-1)=e+2 by unfold e;omega]
  exact large

omit [Fact q.Prime] in
theorem many_four (Q:q.Prime) (R:q%24=23) (N:ℕ):
    ∃a b:ℕ,∃S:Finset ℕ,S.card=N ∧
      ∀p∈S,N<p ∧ SeamData q p a b ∧
        2^(a+1)+(q-1)*(q^b-(p+1))+4*((q^b-(p+1))/(q-1))+N<q*(p+1) ∧
        q*(p+1)≤2^(a+1)+((q-1)*(q^b-(p+1))+6*((q^b-(p+1))/(q-1))) ∧
        exactFormula (2*q*p)=p^2*(2^(a+1)*q^(b+2)):=by
  let _ : Fact q.Prime:=⟨Q⟩
  obtain ⟨S,E⟩:=quad (q:=q) R
  exact many (k:=2) S E (by omega) N

end Torus.Duplex.Reflection
