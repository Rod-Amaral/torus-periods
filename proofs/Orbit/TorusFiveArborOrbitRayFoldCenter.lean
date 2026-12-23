import TorusFiveArborOrbitRayFoldAll
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}

variable {b₀ b₁ u₀ v₀ w₀ h₀ t₀ x₀ y₀ z₀ k₀ D A K:ℕ} {S:Finset ℕ}


theorem central_close (W:0<w) (R:2≤r) (E:c<r*t) (J:r*t≤c+d)
    (M:4*w*d≤t):
    close w (r*(t-d)) c ∧ close w (r*(t+d)) c:=by
  have K:=Nat.mul_le_mul_left r M
  rw [mul_assoc 4,mul_left_comm r 4,mul_left_comm r w] at K
  have B:=Nat.le_mul_of_pos_left d (show 0<r by omega)
  have V:=Nat.le_mul_of_pos_left (r*d) W
  have X:=Nat.mul_le_mul_left w B
  have Y:=Nat.mul_le_mul_left w E.le
  have U:=Nat.mul_le_mul_left w J
  rw [mul_add] at U
  rw [close,close,Nat.mul_sub,Nat.mul_add r t]
  simp only [add_mul,one_mul,Nat.mul_sub,Nat.mul_add]
  omega

theorem Around.paired (R:2≤r) (A:Around r p d)
    (M:16*r*r*d≤p+1):Paired r d (p+1+d) p:=by
  intro l L
  obtain ⟨j,J,H⟩:=A _ L
  rw [show 16*r*r=4*(4*r*r) by ring] at M
  exact ⟨j,central_close (by positivity) R J H M⟩

theorem two_complement (M:2≤m) (H:h.Prime) (B:0<b) (Z:m<h)
    (R:r=m*h^b) (D:q∈r.primeFactors):2≤ordCompl[q] r:=by
  obtain ⟨Q,_,V⟩:=Nat.mem_primeFactors.mp D
  have T:=Nat.ordCompl_pos q V
  by_contra! L
  have K:=Nat.ordProj_mul_ordCompl_eq_self r q
  rw [show ordCompl[q] r=1 by omega,mul_one] at K
  have E:h∣q^(r.factorization q):=by
    rw [K,R]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ B.ne') _
  have :=(Nat.prime_dvd_prime_iff_eq H Q).mp (H.dvd_of_dvd_pow E)
  subst q
  have C:=(Nat.coprime_of_lt_prime (by omega) Z H).symm.pow_right (r.factorization h)
  change m.Coprime (ordProj[h] r) at C
  rw [K,R] at C
  exact (by have :=C.of_dvd_right (dvd_mul_right ..);simp at this;omega)

theorem tail_all (M:2≤m) (H:h.Prime) (B:0<b) (Z:m<h)
    (R:r=m*h^b) (J:TailRoom m (h^b))
    (P:p.Prime) (G:129*(d+8*r)+257≤p)
    (A:Around r p d) (W:16*r*r*d≤p+1):AllDrop r p:=by
  have Y:2≤r:=by rw [R];exact M.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos H.pos))
  have F:=tail_reserve M H B Z R P J G (A.paired Y W) (by omega)
  exact F.all_drop P (by omega) (by omega) A Y (fun _=>two_complement M H B Z R)

end Torus.High
