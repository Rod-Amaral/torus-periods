import TorusFiveArborOrbitRayDawnExtract
namespace Torus.Duplex.Ridge.Rain
open Finset Dawn
open scoped Classical Pointwise
noncomputable section
variable {K m n h k d q:ℕ} [Fact q.Prime]
local notation "F" => ZMod q
variable {X Y:Finset (ZMod q)} {x y z g:ZMod q} {T:Finset (ZMod q×ZMod q)}


variable {α β:Type} [DecidableEq β]

def collisions (A:Finset α) (f:α→β):Finset (α×α):=
  (A×ˢA).filter (fun t=>f t.1=f t.2)

theorem coll (A:Finset α) (f:α→β):
    A.card^2≤(A.image f).card*(collisions A f).card:=by
  let V:=A.image f
  let U:=collisions A f
  let W z:=A.filter (fun t=>f t=z)
  have H:∑z∈V,(W z).card=A.card:=by
    refine Eq.trans (sum_card_fiberwise_eq_card_filter A V f) ?_
    exact congrArg card (filter_true_of_mem (fun x I=>mem_image_of_mem f I))
  have J:∑z∈V,(W z).card^2=U.card:=by
    have B:=sum_card_fiberwise_eq_card_filter U V (fun t=>f t.1)
    rw [filter_true_of_mem (fun t (I:t∈U)=>show f t.1∈V from mem_image_of_mem f (mem_product.mp (mem_filter.mp I).1).1)] at B
    refine Eq.trans ?_ B
    apply sum_congr rfl
    intro z _
    rw [sq,←card_product]
    apply congrArg card
    ext ⟨x,y⟩
    rw [mem_product]
    constructor
    · rintro ⟨I,L⟩
      obtain ⟨R,M⟩:=mem_filter.mp I
      obtain ⟨S,N⟩:=mem_filter.mp L
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨R,S⟩,M.trans N.symm⟩,M⟩
    intro I
    obtain ⟨L,M⟩:=mem_filter.mp I
    obtain ⟨P,Q⟩:=mem_filter.mp L
    exact ⟨mem_filter.mpr ⟨(mem_product.mp P).1,M⟩,
      mem_filter.mpr ⟨(mem_product.mp P).2,Q.symm.trans M⟩⟩
  have C:=cauchy V (fun z=>(W z).card)
  rwa [H,J] at C

end
end Torus.Duplex.Ridge.Rain
