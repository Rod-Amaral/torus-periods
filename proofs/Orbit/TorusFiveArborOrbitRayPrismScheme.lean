import TorusFiveArborOrbitRayPrismChord
namespace Torus.Duplex.Reflection
open Digits Ovals Mix Finset
open scoped Classical
noncomputable section
variable {q:ℕ} [Fact q.Prime]
local notation "K" => ZMod q
variable {a b d e f g h r s t u v w x y z:ZMod q}

variable {i j k:Root} {P Q:Vec q}


theorem Plane.scheme (H:Plane a b):∃S:Loom.Scheme q,S.hot.card=4:=by
  obtain ⟨m,M⟩:∃m:Root→K×K,∀i,Rep a b i (m i).1 (m i).2:=by
    apply Classical.axiomOfChoice (β:=fun _:Root=>K×K) (r:=fun i m=>Rep a b i m.1 m.2)
    intro i
    obtain ⟨x,y,G⟩:=H.rep i
    exact ⟨(x,y),G⟩
  let f:Root→K:=fun i=>(m i).1
  let g:Root→K:=fun i=>(m i).2
  have I:Function.Injective f:=by
    intro i j E
    by_contra N
    exact Rep.distinct H (M i) (M j) N E
  let h:=Function.extend f g (fun _=>0)
  have R (i:Root):Rep a b i (f i) (h (f i)):=by
    unfold h
    rw [I.extend_apply]
    exact M i
  have P:2<q:=by have :=H.big;omega
  refine ⟨⟨P,univ.image f,h,paint a b,?_,?_,?_,?_⟩,?_⟩
  · intro u U
    obtain ⟨i,_,rfl⟩:=mem_image.mp U
    exact Rep.one H (R i)
  · intro u U v V N w
    obtain ⟨i,_,rfl⟩:=mem_image.mp U
    obtain ⟨j,_,rfl⟩:=mem_image.mp V
    exact Rep.avoid H (R i) (R j) (fun E=>N (congrArg f E)) w
  · intro u U v V N w W L J
    obtain ⟨i,_,rfl⟩:=mem_image.mp U
    obtain ⟨j,_,rfl⟩:=mem_image.mp V
    obtain ⟨k,_,rfl⟩:=mem_image.mp W
    exact Rep.cap H (R i) (R j) (R k) (fun E=>N (congrArg f E))
      (fun E=>L (congrArg f E)) (fun E=>J (congrArg f E))
  · intro u U v w N E
    obtain ⟨i,_,rfl⟩:=mem_image.mp U
    exact Rep.chord H (R i) N E
  change (univ.image f).card=4
  rw [card_image_of_injective _ I,card_univ]
  decide

theorem quad (H:q%24=23):∃S:Loom.Scheme q,S.hot.card=4:=by
  obtain ⟨a,b,E⟩:=ZMod.sq_add_sq q (-1)
  exact Plane.scheme (a:=a) (b:=b) ⟨good H,E⟩

end
end Torus.Duplex.Reflection
