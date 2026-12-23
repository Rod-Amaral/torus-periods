import TorusFiveArborOrbitRayBridge
namespace Torus.OrbitRay
open Finset Polynomial
open scoped Classical
noncomputable section
variable {R : Type} [CommRing R] {w v c : ℕ→R} {d s p a b n j r : ℕ}

variable [Fact p.Prime]
local notation "K" => ZMod p
local notation "Pt" => XY p
variable {F G W X₀:XY p→ZMod p} {O j₀ u v:XY p} {S:Finset (XY p)} {k h m:ℕ}
open ArcGap TangentProof Interp
variable {I:Type} [Fintype I] {U:I→XY p} {T:Tangents S d}
variable {f g:ℕ→(ZMod p)[X]} {A B:(ZMod p)[X]}

theorem Biform.broken (B:Biform T) (D:2<p) (x y:Pt):B.value x y=0:=by
  let z:=link x y 2
  have two:(2:K)≠0:=by
    have H:¬p∣2:=fun L=>D.not_ge (Nat.le_of_dvd (by decide) L)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp H
  have Z:link z y 2=x:=by
    ext <;>simp only [z,link] <;>ring
  have Y:link y x (-1)=z:=by
    ext <;>simp only [z,link] <;>ring
  have E:B.value x y=B.value y z:=by
    apply mul_left_cancel₀ (pow_ne_zero d two)
    rw [←B.rule x y 2,B.swap x z,B.swap y z,mul_left_comm ((2:K)^d),←B.rule z y 2,Z]
  have A:B.value y z= -B.value x y:=by
    rw [←Y,B.rule,B.swap y x,pow_succ',←mul_assoc,mul_left_comm,←mul_pow]
    simp
  apply (mul_eq_zero.mp (show 2*B.value x y=0 by linear_combination E+A)).resolve_left two

theorem starting (T:Tangents S d) (D:0<d) (M:2<p) (C:1<S.card):
    ∃F:Pt→K,Shape (2*d) F ∧ F≠0 ∧ ∀x∈S,F x=0:=by
  by_contra N
  have H:Determines S (2*d):=by
    intro F P Y
    by_contra L
    exact N ⟨F,P,L,Y⟩
  obtain ⟨B⟩:=H.biform T D
  obtain ⟨x,X₁,y,Y,J⟩:=one_lt_card.mp C
  have R:=B.broken M x y
  rw [B.row _ X₁] at R
  exact T.nz x X₁ y Y J R

end
end Torus.OrbitRay
