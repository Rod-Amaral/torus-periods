import TorusFiveArborOrbitRayEmberBank
namespace Torus.Duplex.Dusk
open Finset Ridge.Rivulet
open scoped Classical
noncomputable section
variable {q h n:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable {p r s:Spot q} {S:Finset (Spot q)} {x y z a b c d:ZMod q}

theorem Bank.tip (L:Bank S):∃f:F → F,∀p∈S,f p.1=p.2:=by
  let f:F → F:=fun x=>if H:∃p∈S,p.1=x then H.choose.2 else 0
  refine ⟨f,?_⟩
  intro p P
  have H:∃r∈S,r.1=p.1:=⟨p,P,rfl⟩
  have E:H.choose=p:=L.injective H.choose_spec.1 P H.choose_spec.2
  rw [show f p.1=H.choose.2 from dite_eq_left H,E]

theorem Bank.frame (L:Bank S) (O:2<q) (M:S.card=h):Nonempty (Frame q h):=by
  subst h
  obtain ⟨f,T⟩:=L.tip
  refine ⟨⟨O,S.image Prod.fst,f,card_image_of_injOn L.injective,graph S,degree L.out,
    L.sparse,L.owns.alone,rare S,rare_size _,fun v V=>away L.out L.paths V,?_,?_,?_⟩⟩
  · intro u U v V D w
    obtain ⟨r,R,rfl⟩:=mem_image.mp U
    obtain ⟨s,I,rfl⟩:=mem_image.mp V
    rw [T r R,T s I]
    exact (L.joins _ R _ I (fun E=>D (congrArg Prod.fst E))).misses w
  · intro u U v V D w W E J
    obtain ⟨p,P,rfl⟩:=mem_image.mp U
    obtain ⟨r,R,rfl⟩:=mem_image.mp V
    obtain ⟨s,I,rfl⟩:=mem_image.mp W
    rw [T p P,T r R,T s I]
    exact L.cap _ P _ R _ I (fun H=>D (congrArg Prod.fst H)) (fun H=>E (congrArg Prod.fst H))
      (fun H=>J (congrArg Prod.fst H))
  intro u U v w D E
  obtain ⟨p,P,rfl⟩:=mem_image.mp U
  rw [T p P] at E
  exact ⟨p,P,chord D E⟩

end
end Torus.Duplex.Dusk
