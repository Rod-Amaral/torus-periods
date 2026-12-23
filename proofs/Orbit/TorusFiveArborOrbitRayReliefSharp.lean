import TorusFiveArborOrbitRayReliefMain
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}

variable {u v w s x y z:ℕ}


theorem shifted (Q:17≤q) (R:16384*q*x≤y) (J:y<16384*q*(x+1))
    (I:y+x<p) (H:16384*q*(p-(y+x))≤y+x) (S:y=z/2):
    2048*q*(p-y)≤y ∧ p+1≤16384*q*(2*(p+1)-z):=by
  rw [mul_assoc 16384] at R J H
  rw [mul_add q x 1,mul_one] at J
  have B:=Nat.le_mul_of_pos_left x (show 0<q by omega)
  have D:=Nat.le_mul_of_pos_left (p-(y+x)) (show 0<q by omega)
  have T:=Nat.mul_le_mul_left q (show 2*(x+1)≤2*(p+1)-z by omega)
  rw [mul_left_comm q 2,mul_add q x 1,mul_one] at T
  have V:q*(p-y)=q*x+q*(p-(y+x)):=by
    rw [←mul_add,show x+(p-(y+x))=p-y by omega]
  rw [mul_assoc 2048,mul_assoc 16384,V]
  omega

set_option maxRecDepth 8192 in
theorem large_omission (Q:q.Prime) (O:17≤q) (N:ℕ):
    ∃a b p:ℕ,N<p ∧ Relief q p a b ∧ p+1≤16384*q*(2*(p+1)-q^(b+1)):=by
  obtain ⟨L,F⟩:=short_prime (16384*q) (by omega)
  obtain ⟨a,b,G,J⟩:=match_power Q (by omega) (2*((N+L+8192*q+2048)+1))
  have B:q^b≤q^(b+1):=Nat.pow_le_pow_right Q.pos (by omega)
  let y:=q^(b+1)/2
  have U:N+L+8192*q+2048≤y:= (Nat.le_div_iff_mul_le (by decide:0<2)).mpr
    (by rw [mul_comm _ 2];exact (Nat.mul_le_mul_left 2 (Nat.le_succ _)).trans (G.trans B))
  let x:=y/(16384*q)
  have V:0≤x:=Nat.zero_le _
  obtain ⟨p,P,I,H⟩:=F (y+x) (by omega)
  have R:16384*q*x≤y:=Nat.mul_div_le _ _
  have K:y<16384*q*(x+1):=by
    rw [mul_comm _ (x+1)]
    exact (Nat.div_lt_iff_lt_mul (by omega:0<16384*q)).mp (Nat.lt_succ_self _)
  have T:=shifted O R K I H (z:=q^(b+1)) rfl
  have S:8192*q+2048≤y:=(Nat.add_le_add_right (Nat.le_add_left _ (N+L)) _).trans U
  exact ⟨a,b,p,by omega,matched_prime Q O P J S (show y<p by omega) T.1,T.2⟩

end Torus.Duplex.Ridge.Palette
