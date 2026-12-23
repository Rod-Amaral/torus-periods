import TorusFiveArborOrbitRayFlareWidth
namespace Torus.Duplex.Ridge.Flare
open Halo (stash stash_base price pays swap more combine single blocked frequency cadence cushion crosses window_sizes)
open Digits Ovals Finset Extension Near Tall Palette Torus.High
variable {a b d m n k p q t j r l R h s K M N:ℕ} [Fact q.Prime]

variable {x y g z e f:ℕ}


theorem many (D₀:Budget q (e+2)) (B₀:e+2<q) (N:ℕ):
    ∃a b:ℕ,∃S:Finset ℕ,S.card=N ∧
      ∀p∈S,N<p ∧ SeamData q p a b ∧
        blocked q (e+2) (p+1) (2^(a+1)+N) (q^b) ∧
        (q-1)*(q*(p+1)+N)+e*(q^b-(p+1))<(q-1)*(2^(a+1)+(q+1)*(q^b-(p+1))) ∧
        exactFormula (2*q*p)=p^2*(2^(a+2)*q^(b+2)):=by
  have Q:q.Prime:=Fact.out
  have O:=D₀.big
  let d:=4096*q
  have P:0<d:=by unfold d;omega
  obtain ⟨_,E,R,_⟩:=frequency O B₀
  obtain ⟨L,F⟩:=many_short_primes N (2*cushion q*d*cadence q e) (by positivity)
  let Y:=16*N+L+16*cadence q e+2*cushion q
  obtain ⟨a,b,G,W⟩:=tilt_windows Q O (d:=d) le_rfl (d*(cadence q e*Y))
  let z:=(q*q^b-2^(a+1))/cadence q e
  let x:=q^b-(q-1)*z
  obtain ⟨J,U,T,X⟩:=window_sizes B₀ W G
  change Y≤z at J
  change 2*((q-1)*z)≤q^b at T
  have V:=Nat.le_mul_of_pos_left z (show 0<q-1 by omega)
  unfold Y at J
  have A:N+L≤x:=by unfold x;omega
  obtain ⟨S,card,Z⟩:=F x (by omega)
  refine ⟨a,b,S,card,?_⟩
  intro p h
  obtain ⟨H,I,B⟩:=Z p h
  have D:=Loom.close_prime P E R (by omega:2*cushion q≤z)
    ((show x≤2^(a+1) by unfold x;omega).trans U) B
  have K:q*q^b-2^(a+1)<cadence q e*(z+1):=by
    rw [mul_comm (cadence q e)]
    exact (Nat.div_lt_iff_lt_mul E).mp (Nat.lt_succ_self _)
  obtain ⟨M,lt,top,large⟩:=crosses O B₀ (by omega:8*cadence q e+8*N≤z)
    (Nat.mul_div_le (q*q^b-2^(a+1)) (cadence q e)) K (by omega) D
    (by omega:p+1=x+(p-x+1))
  have J₁:=W.profile Q H (by omega) top
  refine ⟨by omega,J₁,M,large,cannot D₀ J₁ ?_⟩
  unfold blocked at M ⊢
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_add_right ..) _)) M

end Torus.Duplex.Ridge.Flare
