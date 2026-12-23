import TorusFiveArborOrbitRayRivuletTrn
namespace Torus.Duplex.Ridge.Rivulet
open Finset Dawn
open scoped Classical Pointwise
noncomputable section
variable {K m n h k d q:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable {f g h:G q} {x y z a b c e:F} {p r s:Pt q}


theorem ordered {u:Pt q} (L:p≠r) (A:s≠(u:Pt q)):
    ∃g:G q,act g p=s ∧ act g r=u:=by
  obtain ⟨f,K,C⟩:=orient L
  obtain ⟨h,J,W⟩:=orient A
  exact ⟨h⁻¹*f,by rw [act_mul,K,←J,cancel],by rw [act_mul,C,←W,cancel]⟩

theorem bound (q:ℕ) [Fact q.Prime]:
    Fintype.card (G q)≤(q+1)^3:=by
  let f:=fun g:G q=>(act g none,act g (some 0),act g (some 1))
  have C:Function.Injective f:=by
    intro g h E
    simp only [f,Prod.mk.injEq] at E
    obtain ⟨A,B,C⟩:=E
    have H:h⁻¹*g=1:=id_three (by rw [act_mul,A,cancel])
      (by rw [act_mul,B,cancel]) (by rw [act_mul,C,cancel])
    exact inv_mul_eq_one.mp H |>.symm
  have K:=Fintype.card_le_of_injective f C
  simp only [Fintype.card_prod,Pt,Fintype.card_option,ZMod.card] at K
  exact K.trans (le_of_eq (by ring))

end
end Torus.Duplex.Ridge.Rivulet
