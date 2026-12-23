import TorusFiveArborOrbitRayFoldBand
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}

variable {b₀ b₁ u₀ v₀ w₀ h₀ t₀ x₀ y₀ z₀ k₀ D A K:ℕ} {S:Finset ℕ}


theorem around_many (R:2≤r) (N:ℕ):
    ∃d:ℕ,∃S:Finset ℕ,S.card=N ∧ ∀p∈S,p.Prime ∧ N<p ∧
      129*(d+8*r)+257≤p ∧ 16*r*r*d≤p+1 ∧ Around r p d:=by
  let d:=scaleCost r
  have D:0<d:=by unfold d scaleCost;positivity
  obtain ⟨L,F⟩:=many_short_primes N (16*d) (by omega)
  obtain ⟨k,K,G⟩:=matching (by omega:0<r) (by omega:0<4*d) Nat.prime_two.pos
    ((r+N+L)*d+(N+L)*r)
  let z:=2^k
  have U:k<z:=Nat.lt_two_pow_self
  let w:=z/d
  have W:r+N+L≤w:=(Nat.le_div_iff_mul_le D).mpr (by omega)
  have V:d*w≤z:=Nat.mul_div_le ..
  have J:z≤2*d*w:=by
    have X:z<(w+1)*d:=(Nat.div_lt_iff_lt_mul D).mp (Nat.lt_succ_self _)
    have E:=Nat.mul_le_mul_right d (show w+1≤2*w by omega)
    rw [mul_right_comm 2] at E
    omega
  let x:=(z+2*w)/r
  have Y:N+L≤x:=(Nat.le_div_iff_mul_le (by omega:0<r)).mpr (by omega)
  obtain ⟨S,E,A⟩:=F x (by omega)
  refine ⟨8*w,S,E,fun p Z=>?_⟩
  obtain ⟨P,I,T⟩:=A p Z
  obtain ⟨O,B,X⟩:=inside_scale R (by rfl:d=scaleCost r) (by omega) V J rfl I T
  have M:4096*w≤p:=(Nat.mul_le_mul_right w (by nlinarith:4096≤1024*r*r)).trans X
  refine ⟨P,by omega,by omega,?_,fun l H=>?_⟩
  · rw [show 16*r*r*(8*w)=128*(r*r*w) by ring]
    rw [show 1024*r*r*w=1024*(r*r*w) by ring] at X
    omega
  obtain ⟨j,C⟩:=G l H
  obtain ⟨C₀,C₁⟩:=band_close (by omega:0<w) D J C
  rw [mul_add,mul_one]
  exact ⟨j,by omega,by omega⟩

end Torus.High
