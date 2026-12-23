import TorusFiveArborOrbitRayEmberLine
namespace Torus.Duplex.Dusk
open Finset Ridge.Rivulet
open scoped Classical
noncomputable section
variable {q h n:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable {p r s:Spot q} {S:Finset (Spot q)} {x y z a b c d:ZMod q}

def shadow (r s:Spot q):Finset (Spot q):=
  univ.image fun x:F=>(x,(through r s).1*x+(through r s).2)

def banned (S:Finset (Spot q)):Finset (Spot q):=
  S.biUnion fun r=>S.biUnion fun s=>same S r s ∪ shadow r s

def cost (h:ℕ):ℕ:=(3+2*h^3)*h^2

theorem cost_mono {h k:ℕ} (H:h≤k):cost h≤cost k:=by
  unfold cost
  gcongr

theorem banned_size (S:Finset (Spot q)):(banned S).card≤cost S.card*q:=by
  rw [cost,show (3+2*S.card^3)*S.card^2*q=S.card*(S.card*((2+2*S.card^3)*q+q)) by ring]
  apply gather
  intro r _
  apply gather
  intro s _
  exact (card_union_le _ _).trans (Nat.add_le_add (same_size S r s) (image_size _))

theorem accessible (V:p∉banned S):openPair S p:=by
  intro r R s T E
  exact V (mem_biUnion.mpr ⟨r,R,mem_biUnion.mpr ⟨s,T,mem_union_left _ E⟩⟩)

theorem misses (V:p∉banned S) (R:r∈S) (T:s∈S) (D:r.1≠s.1):¬row r s p:=by
  intro E
  have B:p∈shadow r s:=
    mem_image.mpr ⟨p.1,mem_univ _,Prod.ext rfl (E.sits' D).symm⟩
  exact V (mem_biUnion.mpr ⟨r,R,mem_biUnion.mpr ⟨s,T,mem_union_right _ B⟩⟩)

structure Bank (S:Finset (Spot q)):Prop where
  out:∀p∈S,outside p
  joins:∀r∈S,∀s∈S,r≠s → links r s
  cap:∀p∈S,∀r∈S,∀s∈S,p≠r → p≠s → r≠s → ¬row p r s
  paths:orderly S
  sparse:Sparse (graph S) univ
  owns:apart S

structure Fresh (S:Finset (Spot q)) (p:Spot q):Prop where
  out:outside p
  joins:∀r∈S,links p r
  spare:p∉banned S

end
end Torus.Duplex.Dusk
