import TorusFiveArborMixDegree
namespace Torus.Mirror.Spin.Mixing
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z v w α β : ZMod p} {D:Curve p}

theorem first (P:2<p) (N:delta D y≠0) (A:α≠0) (B:α≠1)
    (Z:∀x∈V,x≠y)
    (H:∀x∈V,∃w,w≠y ∧ slope D y w=α*slope D y x ∧
      offset D y w=α*offset D y x+β):V.card≤6:=by
  let K:=param D y P N
  let c:=K.e*K.s-K.r*shift D y
  let R:=fun x:F=>x-y
  rw [←card_image_of_injective V (f:=R) (fun _ _ h=>sub_left_inj.mp h)]
  apply bound (K:=K) (β:=K.r*β+(1-α)*c) A B
  · intro x X
    obtain ⟨v,I,rfl⟩:=mem_image.mp X
    exact sub_ne_zero.mpr (Z v I)
  intro x X
  obtain ⟨v,I,rfl⟩:=mem_image.mp X
  obtain ⟨w,W,E,G⟩:=H v I
  refine ⟨w-y,sub_ne_zero.mpr W,?_,?_⟩
  · unfold R K
    rw [valR,valR,E]
  unfold R c K
  rw [valZ P N W,valZ P N (Z v I),G]
  ring

def changeOf (D:Curve p) (y:F) (i:F×F):F×F:=
  let a:=slope D y i.2/slope D y i.1
  (a,offset D y i.2-a*offset D y i.1)

theorem specification (Nx:slope D y x≠0) (Nz:slope D y z≠0)
    (E:changeOf D y (x,z)=(α,β)):
    α≠0 ∧ slope D y z=α*slope D y x ∧ offset D y z=α*offset D y x+β:=by
  obtain ⟨rfl,rfl⟩:=Prod.mk.inj E
  exact ⟨div_ne_zero Nz Nx,(div_mul_cancel₀ _ Nx).symm,by ring⟩

#print axioms first

end
end Torus.Mirror.Spin.Mixing
