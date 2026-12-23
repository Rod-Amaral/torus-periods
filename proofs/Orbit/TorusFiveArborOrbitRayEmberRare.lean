import TorusFiveArborOrbitRayEmberFix
namespace Torus.Duplex.Dusk
open Finset Ridge.Rivulet
open scoped Classical
noncomputable section
variable {q h n:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable {p r s:Spot q} {S:Finset (Spot q)} {x y z a b c d:ZMod q}

theorem gather {α β:Type} [DecidableEq β] (T:Finset α) (f:α → Finset β) (k:ℕ)
    (B:∀x∈T,(f x).card≤k):(T.biUnion f).card≤T.card*k:=by
  apply card_biUnion_le.trans
  simpa using sum_le_sum (s:=T) B

def orderly (S:Finset (Spot q)):Prop:=
  ∀p∈S,∀r∈S,∀s∈S,p≠r → p≠s → r≠s → turn p*(turn r*turn s)≠1

def stay (f:G q):Finset F:=if f=1 then ∅ else univ.filter (fun v:F=>act f (some v)=some v)
def rare (S:Finset (Spot q)):Finset F:=
  S.biUnion fun p=>S.biUnion fun r=>S.biUnion fun s=>stay (turn p*(turn r*turn s))

theorem stay_size (f:G q):(stay f).card≤2:=by
  by_cases H:f=1
  · simp [stay,H]
  rw [stay,ite_eq_right H]
  exact few_fixed H

theorem rare_size (S:Finset (Spot q)):(rare S).card≤2*S.card^3:=by
  rw [show 2*S.card^3=S.card*(S.card*(S.card*2)) by ring]
  apply gather
  intro p _
  apply gather
  intro r _
  apply gather
  exact fun _ _=>stay_size _

theorem triangle (O:∀p∈S,outside p) (L:orderly S)
    (A:(graph S).edge x y) (B:(graph S).edge x z) (C:(graph S).edge y z):
    x∈rare S:=by
  obtain ⟨p,P,W⟩:=B
  obtain ⟨r,R,V⟩:=C
  obtain ⟨s,T,U⟩:=A
  have E:p≠r:=by rintro rfl;exact U.1 (W.flip.uniq V.flip (O _ P))
  have D:p≠s:=by rintro rfl;exact V.1 (U.uniq W (O _ P))
  have J:r≠s:=by rintro rfl;exact W.1 (U.flip.uniq V (O _ R))
  refine mem_biUnion.mpr ⟨p,P,mem_biUnion.mpr ⟨r,R,mem_biUnion.mpr ⟨s,T,?_⟩⟩⟩
  rw [stay,ite_eq_right (L _ P _ R _ T E D J)]
  exact mem_filter.mpr ⟨mem_univ _,by rw [act_mul,act_mul,U.send (O _ T),
    V.send (O _ R),W.flip.send (O _ P)]⟩

theorem away (O:∀p∈S,outside p) (L:orderly S) (B:x∉rare S):
    Alone (graph S) (near (graph S) univ x):=
  fun _ Y _ Z E=>B (triangle O L (neighbors.mp Y).2 (neighbors.mp Z).2 E)

end
end Torus.Duplex.Dusk
