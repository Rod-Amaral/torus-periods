import TorusFiveArborOrbitRayLoomWindow
namespace Torus.Duplex.Loom
open Digits Ovals Mix Finset
open scoped Classical
variable {a b d c r m n t p q:ℕ} [Fact q.Prime]

open Torus.High Ridge Ridge.Palette
variable {K N M y x h g:ℕ}


omit [Fact q.Prime] in
theorem many (Q:q.Prime) (O:17≤q) (N:ℕ):
    ∃a b:ℕ,∃S:Finset ℕ,S.card=N ∧
      ∀p∈S,N<p ∧ SeamData q p a b ∧
        2^(a+1)+(q-1)*(q^b-(p+1))+N<q*(p+1) ∧
        q*(p+1)≤2^(a+1)+((q-1)^2+1)*((q^b-(p+1))/(q-1)) ∧
        exactFormula (2*q*p)=p^2*(2^(a+1)*q^(b+2)):=by
  let _ : Fact q.Prime:=⟨Q⟩
  let d:=4096*q
  have P:0<d:=by unfold d;omega
  obtain ⟨C,E,R⟩:=cadence_size (by omega:2<q)
  obtain ⟨L,F⟩:=many_short_primes N (2*cushion q*d*cadence q) (by positivity)
  let Y:=N+L+cadence q+2*cushion q
  obtain ⟨a,b,G,W⟩:=tilt_windows Q O (d:=d) le_rfl (d*(cadence q*Y))
  let z:=(q*q^b-2^(a+1))/cadence q
  let x:=q^b-8*(q-1)*z
  obtain ⟨J,U,T,X⟩:=window_sizes W G
  change Y≤z at J
  change 2*(8*(q-1)*z)≤q^b at T
  have V:=Nat.le_mul_of_pos_left z (show 0<8*(q-1) by omega)
  unfold Y at J
  have A:N+L≤x:=by unfold x;omega
  obtain ⟨S,card,Z⟩:=F x (by omega)
  refine ⟨a,b,S,card,?_⟩
  intro p h
  obtain ⟨H,I,B⟩:=Z p h
  have D:=close_prime P E R (by omega:2*cushion q≤z)
    ((show x≤2^(a+1) by unfold x;omega).trans U) B
  have K:q*q^b-2^(a+1)<cadence q*(z+1):=by
    rw [mul_comm (cadence q)]
    exact (Nat.div_lt_iff_lt_mul E).mp (Nat.lt_succ_self _)
  obtain ⟨M,top,small,large⟩:=crossing (by omega:2<q) (by omega:cadence q≤z)
    (Nat.mul_div_le (q*q^b-2^(a+1)) (cadence q)) K (by omega) D
    (by omega:p+1=x+(p-x+1))
  have J₁:=W.profile Q H (by omega) top
  have J₂:=(Nat.le_div_iff_mul_le (by omega:0<q-1)).mpr
    (by rw [mul_comm];exact small: (8*z-(p-x+1))*(q-1)≤q^b-(p+1))
  have J₃:=large.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ J₂) _)
  exact ⟨by omega,J₁,by omega,J₃,succeeds J₁ J₃⟩

end Torus.Duplex.Loom
