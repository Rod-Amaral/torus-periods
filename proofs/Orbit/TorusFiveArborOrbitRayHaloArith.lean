import TorusFiveArborOrbitRayHaloCostly
namespace Torus.Duplex.Ridge.Halo
open Weighted Peel Mirror.Spin Strips
open Digits Ovals Finset TwoRows
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section
variable {a b d n t q:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (q^b)} {c f:ZMod q} {r:ZMod (2^a)}
variable [Fact q.Prime]
variable {h e R s:ℕ} {U V:Finset (ZMod q)} {X Y:ZMod q→ZMod q} {W:Finset (Fin t)}


def price (q R m w p:ℕ):Prop:=
  (q-1)*((2*q+1)*w)+2*R*m ≤ (q-1)*(p+2*(q+1)*m)+R*w

variable {m p z:ℕ}

omit [Fact q.Prime] in
theorem basic (O:R<q) (L:z≤2*m) (H:2*q*z≤p+2*q*m):price q R m z p:=by
  obtain ⟨v,V⟩:=Nat.exists_eq_add_of_le (by omega:R≤q-1)
  unfold price
  rw [V]
  nlinarith only [Nat.mul_le_mul_left (R+v) H,Nat.mul_le_mul_left v L]

omit [Fact q.Prime] in
theorem short (O:17≤q) (X:R<q) (L:z≤m+2) (H:z≤p) (B:q^2≤m):price q R m z p:=by
  have K:4*q≤m:=by nlinarith
  apply basic X (by omega)
  by_cases Z:z≤m
  · exact (Nat.mul_le_mul_left (2*q) Z).trans (Nat.le_add_left _ _)
  nlinarith only [Nat.mul_le_mul_left (2*q) L,H,K,show m≤z by omega]

omit [Fact q.Prime] in
theorem single (O:17≤q) (L:z=q+1) (H:z+R≤p):price q R q z p:=by
  have E:q=q-1+1:=by omega
  unfold price
  subst z
  generalize q-1=f at E ⊢
  rw [E] at H ⊢
  nlinarith only [Nat.mul_le_mul_left f H]

omit [Fact q.Prime] in
theorem fixed (O:17≤q) (X:R<q) (L:z≤2*q) (M:z≤q+e)
    (H:z+2*((q-1)*e)≤p):price q R q z p:=by
  apply basic X L
  have E:q=q-1+1:=by omega
  generalize q-1=f at E H
  rw [E] at L M ⊢
  nlinarith only [Nat.mul_le_mul_left (2*f) M,H,L]

end
end Torus.Duplex.Ridge.Halo
