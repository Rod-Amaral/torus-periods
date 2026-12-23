import TorusFiveArborOrbitRayCurrentReverse
namespace Torus.Duplex.Ridge.Current
open Finset
open scoped Classical
noncomputable section
variable {q k d n:ℕ} [Fact q.Prime]
local notation "K" => ZMod q
variable {S T:Finset (ZMod q)} {u v w a b c:ZMod q} {f g h:ZMod q→ZMod q}


theorem scale (x:ZMod q) (L:Finset (ZMod q)):
    (univ.filter (fun a=>x+a∈L)).card=L.card:=by
  let V:=univ.filter (fun a=>x+a∈L)
  have D:V.image (x+·)=L:=by
    ext y
    constructor
    · intro I
      obtain ⟨z,M,rfl⟩:=mem_image.mp I
      exact (mem_filter.mp M).2
    exact fun I=>mem_image.mpr ⟨y-x,mem_filter.mpr ⟨mem_univ _,by simpa using I⟩,
      by simp⟩
  exact (card_image_of_injective V (f:= (x+·)) (fun _ _ h=>add_left_cancel h)).symm.trans
    (congrArg card D)

theorem errors (T:Finset (ZMod q)):
    ∑a,(diff T a).card=2*T.card*(Tᶜ).card:=by
  unfold diff
  trans ∑x:ZMod q,(univ.filter (fun a=>¬(x+a∈T ↔ x∈T))).card
  · simp only [card_filter]
    exact sum_comm
  have E:∀x:ZMod q,(univ.filter (fun a=>¬(x+a∈T ↔ x∈T))).card=
      if x∈T then (Tᶜ).card else T.card:=by
    intro x
    by_cases J:x∈T
    · simpa [J] using scale x Tᶜ
    simpa [J] using scale x T
  simp_rw [E]
  have F:(univ.filter (fun x=>x∉T))=Tᶜ:=by ext; simp
  rw [sum_ite,F]
  simp
  ring

end
end Torus.Duplex.Ridge.Current
