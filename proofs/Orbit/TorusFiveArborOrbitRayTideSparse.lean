import TorusFiveArborOrbitRayTideCompress
import TorusFiveArborOrbitRayBrookEndgame
namespace Torus.Duplex.Ridge.Tide
open Rivulet
open Finset Dawn
open scoped Classical Pointwise
noncomputable section
variable {K m n h k d q:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable {f g h:G q} {x y z a b c e:ZMod q} {p r s:Pt q}

variable {S T:Finset (G q)} {u v:Pt q→ℤ}


def sends (S:Finset (G q)) (p r:Pt q):Finset (G q):=S.filter (fun g=>act g p=r)

def sparse (S:Finset (G q)):Prop:=∀p r:Pt q,(sends S p r).card≤2

theorem sloping (S:Finset (G q)):(derived S).card≤S.card^2:=by
  refine card_image_le.trans ?_
  simpa only [card_product,pow_two] using card_le_card (show off S⊆S×ˢS from filter_subset _ _)

theorem thin.dense (H:thin S) (B:2≤S.card):S.card^2≤4*(derived S).card:=by
  have E:=(Brook.fibers (off S) (derived S) quot (fun _ I=>mem_image_of_mem _ I)
    (fun g _=>H g))
  have C:(off S).card+S.card=S.card^2:=by
    let V:=(S×ˢS).filter (fun t=>t.1=t.2)
    have A:V.card≤S.card:=by
      apply card_le_card_of_injOn Prod.fst
      · intro p I
        exact (mem_product.mp (mem_filter.mp I).1).1
      intro p I q J R
      exact Prod.ext R ((mem_filter.mp I).2.symm.trans (R.trans (mem_filter.mp J).2))
    have L:S.card≤V.card:=by
      apply card_le_card_of_injOn (fun x=>(x,x))
      · exact fun _ I=>mem_filter.mpr ⟨mem_product.mpr ⟨I,I⟩,rfl⟩
      exact fun _ _ _ _ E=>(Prod.mk.inj E).1
    rw [add_comm,show S.card+(off S).card=V.card+(off S).card by rw [le_antisymm A L]]
    unfold V off
    rw [card_filter_add_card_filter_not,card_product,pow_two]
  nlinarith

theorem reversed (S:Finset (G q)) (g:G q) (H:g∈derived S):g⁻¹∈derived S:=by
  obtain ⟨⟨a,b⟩,J,rfl⟩:=mem_image.mp H
  obtain ⟨V,W⟩:=mem_filter.mp J
  obtain ⟨A,B⟩:=mem_product.mp V
  exact mem_image.mpr ⟨(b,a),mem_filter.mpr ⟨mem_product.mpr ⟨B,A⟩,Ne.symm W⟩,
    by simp [quot]⟩

theorem sparse.limited (H:sparse S) (p r:Pt q):
    (sends (derived S) p r).card≤2*S.card:=by
  let W:=fun y:G q=>sends S (act y⁻¹ p) r
  let U:=S.sigma W
  have E:sends (derived S) p r⊆U.image (fun t=>t.2/t.1):=by
    intro g J
    obtain ⟨I,M⟩:=mem_filter.mp J
    obtain ⟨⟨x,y⟩,V,rfl⟩:=mem_image.mp I
    obtain ⟨X,Y⟩:=mem_product.mp (mem_filter.mp V).1
    rw [quot,div_eq_mul_inv,act_mul] at M
    exact mem_image.mpr ⟨⟨y,x⟩,mem_sigma.mpr ⟨Y,mem_filter.mpr ⟨X,M⟩⟩,rfl⟩
  refine (card_le_card E).trans (card_image_le.trans ?_)
  rw [show U=S.sigma W by rfl,card_sigma,mul_comm,←smul_eq_mul]
  exact sum_le_card_nsmul _ _ _ (fun y _=>H _ _)

end
end Torus.Duplex.Ridge.Tide
