import TorusFiveArborOrbitRayEmberJoin
namespace Torus.Duplex.Dusk
open Finset Ridge.Rivulet
open scoped Classical
noncomputable section
variable {q h n:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable {p r s:Spot q} {S:Finset (Spot q)} {x y z a b c d:ZMod q}

def blocked :Pt q → Pt q → Finset (Spot q)
  | none, none => ∅
  | none, some x => univ.image (fun y:F=>(x,y))
  | some x, none => univ.image (fun y:F=>(x,y))
  | some x, some y => univ.image (fun z:F=>(z,(x+y)*z-x*y))

theorem image_size (f:F → Spot q):(univ.image f).card≤q:=by
  simpa only [card_univ,ZMod.card] using card_image_le (s:=(univ:Finset F)) (f:=f)

theorem blocked_size (u v:Pt q):(blocked u v).card≤q:=by
  cases u <;> cases v <;> rw [blocked] <;> first | exact image_size _ | simp

theorem forbidden {u v:Pt q} (O:outside p) (L:act (turn p) u=v):p∈blocked u v:=by
  subst v
  cases u with
  | none=>
    rw [turn,Ridge.Mist.ray_top O,blocked]
    exact mem_image.mpr ⟨p.2,mem_univ _,rfl⟩
  | some a=>
    cases K:act (turn p) (some a) with
    | none=>
      have I:a=p.1:=Option.some.inj (inj (turn p) (K.trans (Ridge.Mist.ray_pole O).symm))
      subst a
      rw [blocked]
      exact mem_image.mpr ⟨p.2,mem_univ _,rfl⟩
    | some b=>
      rw [blocked]
      exact mem_image.mpr ⟨p.1,mem_univ _,Prod.ext rfl (Ridge.Mist.ray_line O K).symm⟩

def same (S:Finset (Spot q)) (r s:Spot q):Finset (Spot q):=
  (blocked (some r.1) (some s.1) ∪ blocked none (act (turn r) (some s.1))) ∪
    (rare S).biUnion fun a=>blocked (some a) (act (turn r) (act (turn s) (some a)))

theorem same_size (S:Finset (Spot q)) (r s:Spot q):
    (same S r s).card≤(2+2*S.card^3)*q:=by
  rw [add_mul,two_mul]
  apply (card_union_le _ _).trans
  apply Nat.add_le_add
  · exact (card_union_le _ _).trans (Nat.add_le_add (blocked_size _ _) (blocked_size _ _))
  exact (gather _ _ q (fun _ _=>blocked_size _ _)).trans (Nat.mul_le_mul_right q (rare_size _))

def openPair (S:Finset (Spot q)) (p:Spot q):Prop:=∀r∈S,∀s∈S,p∉same S r s

end
end Torus.Duplex.Dusk
