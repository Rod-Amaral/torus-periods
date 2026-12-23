import TorusFiveArborOrbitRayRainbow
namespace Torus.Near.Trit
open Finset Tall
open scoped Classical
variable {b t p N k u v d n : ℕ} {I J : Type}

theorem space_three (Y:273*d+414≤p):Space 3 p d:=by
  have B:Enough (3^1) 1 p d:=by
    intro i I
    have X:i=0:=by omega
    subst i
    rw [budget,pow_one]
    unfold loss
    omega
  simpa only [pow_one] using power_space Nat.prime_three B

theorem near_upper (P:p.Prime) (R:ArcRoom 3 p d) (Y:273*d+414≤p)
    (M:3*(p+1)≤tau (3*p) (3^(b+1)*p)+d):
    tau (3*p) (3^(b+1)*p)≤limit b (p+1):=by
  let _ : Fact p.Prime:=⟨P⟩
  have C:Nat.Coprime 3 p:=(Nat.coprime_primes Nat.prime_three P).mpr (by omega)
  have B:0<3^(b+1):=Nat.pow_pos Nat.prime_three.pos
  obtain ⟨f,K₁⟩:=tau_spec (show 0<3*p by omega) (Nat.mul_pos B P.pos)
  have L:=C.mul_left (C.pow_left (b+1))
  have H:Multi 3 (3^(b+1)) p d f:=⟨L.mul_right L,by omega,K₁,
    by rw [Fintype.card_fin];exact M,by omega⟩
  obtain ⟨w,J,Q⟩:=H.cover_rainbow B (space_three Y) (by omega) R
  apply Form.ceiling
  exact ⟨f,w,⟨fun i _ j _=>J i j,fun i _ j _ l _ A U V E W=>(Q i j l A U V W).1 E⟩⟩

theorem near_exact (P:p.Prime) (R:ArcRoom 3 p d) (Y:273*d+414≤p)
    (T:10*(p+1)≤10*3^b+7*(d+1)):
    tau (3*p) (3^(b+1)*p)=limit b (p+1):=by
  apply le_antisymm _ (prime_lower P (by omega) (by omega))
  by_contra! L
  have M:3*(p+1)≤tau (3*p) (3^(b+1)*p)+d:=by unfold limit at L;omega
  exact L.not_ge (near_upper P R Y M)

def prior (b p:ℕ):=3*(p+1)-(limit b (p+1)+1)

theorem exact_edge (P:p.Prime) (R:ArcRoom 3 p (prior b p)) (Y:273*prior b p+414≤p):
    tau (3*p) (3^(b+1)*p)=min (3*(p+1)) ((11*(p+1)+10*3^b)/7):=by
  apply near_exact P R Y
  unfold prior limit;omega

end Torus.Near.Trit
