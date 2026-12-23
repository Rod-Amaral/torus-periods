import TorusFiveArborOrbitRayFlareBudget
namespace Torus.Duplex.Ridge.Flare
open Halo (stash stash_block stash_base stash_disjoint stash_mono stash_old stash_piece Incidence flip match_three)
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


open Halo (price pays swap more combine single)

variable {m p z:ℕ}

omit [Fact q.Prime] in
theorem basic (O:17≤q) (X:R+8≤2*q) (L:z≤2*m)
    (H:z+2*((q-1)*z)≤p+2*((q-1)*m)):price q R m z p:=by
  obtain ⟨v,V⟩:=Nat.exists_eq_add_of_le (by omega:R≤2*(q-1))
  have E:q=q-1+1:=by omega
  unfold price
  generalize q-1=f at E V H ⊢
  rw [E]
  nlinarith only [Nat.mul_le_mul_left f H,Nat.mul_le_mul_left v L,
    congrArg (·*m) V,congrArg (·*z) V]

omit [Fact q.Prime] in
theorem short (O:17≤q) (X:R+8≤2*q) (L:z≤m+2) (H:z≤p) (B:q^2≤m):price q R m z p:=by
  have K:17≤m:=by nlinarith
  obtain ⟨v,V⟩:=Nat.exists_eq_add_of_le (by omega:R+6≤2*(q-1))
  have E:q=q-1+1:=by omega
  unfold price
  generalize q-1=f at E V ⊢
  rw [E] at B ⊢
  nlinarith only [Nat.mul_le_mul_left f H,Nat.mul_le_mul_left v (show z≤2*m by omega),
    congrArg (·*m) V,congrArg (·*z) V,Nat.mul_le_mul_left (f^2) L,B,L,K]

omit [Fact q.Prime] in
theorem fixed (O:17≤q) (X:R+8≤2*q) (L:z≤2*q) (M:z≤q+e)
    (H:z+2*((q-1)*e)≤p):price q R q z p:=by
  apply basic O X L
  nlinarith only [Nat.mul_le_mul_left (2*(q-1)) M,H]

omit [Fact q.Prime] in
theorem double (O:17≤q) (L:z=q+2) (M:4*q≤p)
    (H:3*q+1+R≤p):price q R q z p:=by
  by_cases K:R<q
  · apply Halo.basic K (by omega)
    rw [L]
    nlinarith
  have E:q=q-1+1:=by omega
  unfold price
  subst z
  generalize q-1=f at E ⊢
  rw [E] at H K ⊢
  nlinarith only [Nat.mul_le_mul_left f H,show f+1≤R by omega]

end
end Torus.Duplex.Ridge.Flare
