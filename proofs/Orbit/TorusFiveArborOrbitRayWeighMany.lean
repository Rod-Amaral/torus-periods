import TorusFiveArborOrbitRayWeighWindow
namespace Torus.Duplex.Ridge.Weighted
open Digits Ovals Finset Extension Near Tall Palette Torus.High
variable {a b d m n k p q t j r l:ℕ}
variable {x y h g z K M N:ℕ}

theorem many (Q:q.Prime) (O:17≤q) (N:ℕ):
    ∃a b:ℕ,∃S:Finset ℕ,S.card=N ∧
      ∀p∈S,N<p ∧ SeamData q p a b ∧
        2^(a+1)+(q+1)*(q^b-(p+1))+N<q*(p+1) ∧
        q*(p+1)+N<2^(a+1)+(q-1)*(q^b-(p+1)+4*scraps q b (p+1)) ∧
        exactFormula (2*q*p)=p^2*(2^(a+2)*q^(b+2)):=by
  let _ : Fact q.Prime:=⟨Q⟩
  let d:=4096*q
  have P:0<d:=by unfold d;omega
  have E:0<cadence q:=by unfold cadence;omega
  have R:0<cushion q:=by unfold cushion;omega
  obtain ⟨L,F⟩:=many_short_primes N (2*cushion q*d*cadence q) (by positivity)
  let Y:=16*N+L+16*cadence q+2*cushion q
  obtain ⟨a,b,G,W⟩:=tilt_windows Q O (d:=d) le_rfl (d*(cadence q*Y))
  let z:=(q*q^b-2^(a+1))/cadence q
  let x:=q^b-z
  obtain ⟨J,U,T,X⟩:=window_sizes W G
  change Y≤z at J
  change 2*z≤q^b at T
  unfold Y at J
  have A:N+L≤x:=by unfold x;omega
  obtain ⟨S,card,Z⟩:=F x (by omega)
  refine ⟨a,b,S,card,?_⟩
  intro p h
  obtain ⟨H,I,B⟩:=Z p h
  have D:=Loom.close_prime P E R (by omega:2*cushion q≤z)
    ((show x≤2^(a+1) by unfold x;omega).trans U) B
  have K:q*q^b-2^(a+1)<cadence q*(z+1):=by
    rw [mul_comm (cadence q)]
    exact (Nat.div_lt_iff_lt_mul E).mp (Nat.lt_succ_self _)
  obtain ⟨M,top,large⟩:=crosses (by omega:2<q) (by omega:16*cadence q+16*N≤z)
    (Nat.mul_div_le (q*q^b-2^(a+1)) (cadence q)) K (by omega) D
    (by omega:p+1=x+(p-x+1))
  have J₁:=W.profile Q H (by omega) top
  exact ⟨by omega,J₁,M,large,cannot J₁ (by omega)⟩

end Torus.Duplex.Ridge.Weighted
