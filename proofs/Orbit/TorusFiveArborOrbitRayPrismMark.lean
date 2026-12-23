import TorusFiveArborOrbitRayPrismBody
namespace Torus.Duplex.Reflection
open Digits Ovals Mix Finset
open scoped Classical
noncomputable section
variable {q:ℕ} [Fact q.Prime]
local notation "K" => ZMod q
variable {a b d e f g h r s t u v w x y z:ZMod q}


theorem dry {d:K} (N:¬IsSquare d) (H:x^2=d*y^2):x=0 ∧ y=0:=by
  by_cases Y:y=0
  · rw [Y,zero_pow (by decide:2≠0),mul_zero] at H
    exact ⟨eq_zero_of_pow_eq_zero H,Y⟩
  apply False.elim
  apply N
  have E:(x/y)^2=d:=by rw [div_pow,H,mul_div_cancel_right₀ _ (pow_ne_zero _ Y)]
  rw [←E]
  exact IsSquare.sq _

theorem Good.equal (H:Good q) (E:x^2+y^2+z^2=0) (N:x^2=y^2):x=0 ∧ y=0 ∧ z=0:=by
  obtain ⟨Z,Y⟩:=dry H.two (x:=z) (y:=y) (by linear_combination E-N)
  rw [Y,zero_pow (by decide:2≠0)] at N
  exact ⟨eq_zero_of_pow_eq_zero N,Y,Z⟩

theorem Good.nonzero (H:Good q) {P:Vec q} (E:mass P=0) (N:P≠(0,0,0)):
    mark P≠0:=by
  obtain ⟨X,Y,Z⟩:=P
  simp only [mark,mass,ne_eq,mul_eq_zero,sub_eq_zero,Prod.mk.injEq] at N E ⊢
  rintro ((L|L)|L)
  · exact N (H.equal E L)
  · obtain ⟨J,T,U⟩:=H.equal (x:=Y) (y:=Z) (z:=X) (by linear_combination E) L
    exact N ⟨U,J,T⟩
  obtain ⟨J,T,U⟩:=H.equal (x:=Z) (y:=X) (z:=Y) (by linear_combination E) L
  exact N ⟨T,U,J⟩

theorem Plane.no_zero (H:Plane a b) (u:K):mark (curve a b u)≠0:=
  H.toGood.nonzero (H.point u) (independent H (.inl one_ne_zero))

theorem Plane.nonzero (H:Plane a b):mark (infinity a b)≠0:=
  H.toGood.nonzero H.pole (independent H (.inr one_ne_zero))

end
end Torus.Duplex.Reflection
