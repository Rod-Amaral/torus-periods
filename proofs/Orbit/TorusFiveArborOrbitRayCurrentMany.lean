import TorusFiveArborOrbitRayCurrentErrors
namespace Torus.Duplex.Ridge.Current
open Finset
open scoped Classical
noncomputable section
variable {q k d n:ℕ} [Fact q.Prime]
local notation "K" => ZMod q
variable {S T:Finset (ZMod q)} {u v w a b c:ZMod q} {f g h:ZMod q→ZMod q}


theorem many (H:49*q≤100*T.card) (J:49*q≤100*(Tᶜ).card)
    (C:4*q≤5*S.card) (E:∀x∈S,25*(diff T x).card≤6*q):False:=by
  have B:=Dawn.upper S (fun x=>(diff T x).card) E
  have V:=Dawn.upper Sᶜ (fun x=>(diff T x).card) («K»:=25) (m:=25*q)
    (fun x _=>Nat.mul_le_mul_left _ (by simpa [ZMod.card] using card_le_univ (diff T x)))
  have F:=sum_add_sum_compl S (fun x=>(diff T x).card)
  rw [errors] at F
  have R:=card_add_card_compl S
  rw [ZMod.card] at R
  have L:=(Fact.out:q.Prime).pos
  nlinarith [Nat.mul_le_mul H J,Nat.mul_le_mul_right q C,congrArg (·*q) R]

theorem not_identity (A:close T (hom v a)):a≠1:=by
  intro E
  have B:=A.2
  have H:gap T (hom v a)=univ:=by ext; simp [bad,E,hom]
  rw [H,card_univ,ZMod.card] at B
  have :=(Fact.out:q.Prime).pos
  omega

end
end Torus.Duplex.Ridge.Current
