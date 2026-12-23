import TorusFiveArborOrbitRayReliefLarge
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}

variable {u v w s x y z:ℕ}


theorem shifted_large (O:257≤q) (Y:8192*q+2048≤y) (R:3*q*x≤y) (J:y<3*q*(x+1))
    (I:y+x<p) (H:512*q*(p-(y+x))≤y+x) (S:y=z/2):
    z<2*(p+1) ∧ 4*q*(2*(p+1)-z)≤3*(p+1) ∧ 3*(p+1)≤5*q*(2*(p+1)-z):=by
  rw [mul_assoc 3] at R J
  rw [mul_assoc 512] at H
  rw [mul_add q x 1,mul_one] at J
  have B:=Nat.mul_le_mul_right x O
  have D:=Nat.mul_le_mul_right (p-(y+x)) O
  have T:=Nat.mul_le_mul_left q (show 2*(x+1)≤2*(p+1)-z by omega)
  rw [mul_left_comm q 2,mul_add q x 1,mul_one] at T
  have V:=Nat.mul_le_mul_left q (show 2*(p+1)-z≤2*(x+1)+2*(p-(y+x)) by omega)
  rw [Nat.mul_add q,mul_left_comm q 2,mul_add q x 1,mul_one,mul_left_comm q 2] at V
  rw [mul_assoc 4,mul_assoc 5]
  omega

set_option maxRecDepth 8192 in
theorem large_sharp (Q:q.Prime) (O:257≤q) (N:ℕ):
    ∃p:ℕ,N<p ∧ p.Prime ∧ 16*q+4≤p ∧
      (exactFormula (2*q*p)).factorization q=Nat.clog q (p+1)+1 ∧
      Nat.clog q (2*(p+1))=Nat.clog q (p+1)+1 ∧
      3*(p+1)≤5*q*(2*(p+1)-q^Nat.clog q (p+1)) ∧
      4*q*(2*(p+1)-q^Nat.clog q (p+1))≤3*(p+1):=by
  obtain ⟨L,F⟩:=short_prime (512*q) (by omega)
  obtain ⟨a,b,G,J⟩:=match_power Q (by omega) (2*((N+L+8192*q+2048)+1))
  have B:q^b≤q^(b+1):=Nat.pow_le_pow_right Q.pos (by omega)
  let y:=q^(b+1)/2
  have U:N+L+8192*q+2048≤y:= (Nat.le_div_iff_mul_le (by decide:0<2)).mpr
    (by rw [mul_comm _ 2];exact (Nat.mul_le_mul_left 2 (Nat.le_succ _)).trans (G.trans B))
  let x:=y/(3*q)
  obtain ⟨p,P,I,H⟩:=F (y+x) ((show L≤y by omega).trans (Nat.le_add_right ..))
  have R:3*q*x≤y:=Nat.mul_div_le _ _
  have K:y<3*q*(x+1):=by
    rw [mul_comm _ (x+1)]
    exact (Nat.div_lt_iff_lt_mul (by omega:0<3*q)).mp (Nat.lt_succ_self _)
  have S:8192*q+2048≤y:=(Nat.add_le_add_right (Nat.le_add_left _ (N+L)) _).trans U
  have X:y<p:=(Nat.le_add_right y x).trans_lt I
  obtain ⟨D,V,W⟩:=shifted_large O S R K I H (z:=q^(b+1)) rfl
  have A:16*q+4≤p:=by omega
  obtain ⟨Z,T⟩:=matched_drop Q O P A J D V
  rcases upper_or_exception Q (by omega) P (by omega) with E|⟨E,M,_⟩
  · omega
  have C:Nat.clog q (p+1)=b+1:=by omega
  refine ⟨p,by omega,P,A,E,M,?_⟩
  rw [C]
  exact ⟨W,V⟩

end Torus.Duplex.Ridge.Palette
