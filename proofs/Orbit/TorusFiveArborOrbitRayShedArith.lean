import TorusFiveArborOrbitRayShedThree
namespace Torus.Duplex.Ridge.Peel
open Weighted
open Digits Ovals Finset TwoRows
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section
variable {a b d n t q:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (q^b)} {c f:ZMod q} {r:ZMod (2^a)}
variable [Fact q.Prime]


def funded (q m s p:ℕ):Prop:=
  (q-1)*((2*q+1)*s)+4*m ≤ (q-1)*(p+2*(q+1)*m)+2*s

variable {m p s e:ℕ}

omit [Fact q.Prime] in
theorem basic (O:17≤q) (L:s≤m) (H:s≤p):funded q m s p:=by
  unfold funded
  have E:q-1+1=q:=by omega
  have V:16≤q-1:=by omega
  generalize q-1=f at E V ⊢
  rw [←E]
  nlinarith only [Nat.mul_le_mul_left (f*(2*(f+1)+1)) L,
    Nat.mul_le_mul_left f L,Nat.mul_le_mul_left f H,Nat.mul_le_mul_right m V,
    Nat.mul_le_mul_left (f*(2*(f+1))) L,Nat.zero_le m,Nat.zero_le s]

omit [Fact q.Prime] in
theorem short (O:17≤q) (L:s≤m+2) (H:s≤p) (B:q^2≤m):funded q m s p:=by
  unfold funded
  have E:q-1+1=q:=by omega
  have V:16≤q-1:=by omega
  generalize q-1=f at E V ⊢
  rw [←E] at B ⊢
  nlinarith only [Nat.mul_le_mul_left f H,Nat.mul_le_mul_right m V,
    Nat.mul_le_mul_left (f*(2*(f+1))) L,Nat.zero_le s,B,Nat.zero_le m,Nat.zero_le f]

omit [Fact q.Prime] in
theorem two_more (O:17≤q) (L:s=q+1) (H:s+2≤p):funded q q s p:=by
  unfold funded
  have E:q-1+1=q:=by omega
  generalize q-1=f at E ⊢
  subst s
  rw [←E] at H ⊢
  nlinarith only [Nat.mul_le_mul_left f H]

omit [Fact q.Prime] in
theorem doubled (O:17≤q) (L:s≤q+2) (H:4*q≤p):funded q q s p:=by
  unfold funded
  have E:q-1+1=q:=by omega
  have V:16≤q-1:=by omega
  generalize q-1=f at E V ⊢
  rw [←E] at H L ⊢
  nlinarith only [Nat.mul_le_mul_left (f*(2*(f+1)+1)) L,
    Nat.mul_le_mul_left f H,Nat.mul_le_mul_left f V,V,Nat.zero_le s]

omit [Fact q.Prime] in
theorem fixed (O:17≤q) (L:s≤2*q) (M:s≤q+e)
    (H:s+2*((q-1)*e)≤p):funded q q s p:=by
  unfold funded
  have E:q-1+1=q:=by omega
  have V:16≤q-1:=by omega
  generalize q-1=f at H E V ⊢
  rw [←E] at M L ⊢
  obtain ⟨v,W⟩:=Nat.exists_eq_add_of_le (by omega:1≤f)
  subst f
  nlinarith only [Nat.mul_le_mul_left (1+v) H,Nat.mul_le_mul_left ((1+v)*(1+v)) M,
    Nat.mul_le_mul_left v L]

end
end Torus.Duplex.Ridge.Peel
