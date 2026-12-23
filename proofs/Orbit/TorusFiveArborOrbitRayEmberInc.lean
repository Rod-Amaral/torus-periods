import TorusFiveArborOrbitRayEmberAngles
namespace Torus.Duplex.Dusk
open Finset Ridge.Rivulet
open scoped Classical
noncomputable section
variable {q h n:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable {p r s:Spot q} {S:Finset (Spot q)} {x y z a b c d:ZMod q}

def lights (p:Spot q):Finset (Spot q):=univ.filter fun L=>clear L ∧ sits L p

def arc (S:Finset (Spot q)) (L:Spot q):Finset (Spot q):=
  S.filter fun p=>clear L ∧ sits L p

theorem lights_ident (p:Spot q):lights p=(angles p).image (pivot p):=by
  ext L
  constructor
  · intro E
    obtain ⟨_,A,B⟩:=mem_filter.mp E
    have H:pivot p L.1=L:=by
      refine Prod.ext rfl ?_
      change p.2-L.1*p.1=L.2
      rw [B]
      ring
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,by rwa [H]⟩,H⟩
  intro E
  obtain ⟨m,M,rfl⟩:=mem_image.mp E
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp M).2,pivot_home _ _⟩

theorem lights_size (p:Spot q):(lights p).card=(angles p).card:=by
  rw [lights_ident]
  exact card_image_of_injective _ (fun _ _ E=>congrArg Prod.fst E)

theorem incidences (Q:17≤q) (O:∀p∈S,outside p):
    S.card*(2*q)≤5*(∑L:Spot q,(arc S L).card):=by
  have H (p) (Y:p∈S):2*q≤5*(lights p).card:=by
    rw [lights_size]
    exact angle_size Q (O _ Y)
  apply (Ridge.Dawn.lower S (fun p=>(lights p).card) H).trans
  apply Nat.mul_le_mul_left
  apply le_of_eq
  simp only [lights,arc,card_filter]
  exact sum_comm

theorem total_lines (q:ℕ) [Fact q.Prime]:(univ:Finset (Spot q)).card=q^2:=by
  simp [Spot,ZMod.card,sq]

theorem second_moment (Q:17≤q) (O:∀p∈S,outside p):
    S.card^2≤8*(∑L:Spot q,(arc S L).card^2):=by
  have I:=incidences Q O
  have A:=Ridge.Dawn.cauchy univ (fun L:Spot q=>(arc S L).card)
  rw [total_lines] at A
  apply Nat.le_of_mul_le_mul_left _ (show 0<4*q^2 by have :0<q:=(by omega);positivity)
  have Z:=Nat.pow_le_pow_left I 2
  nlinarith only [Z,Nat.mul_le_mul_left 25 A,
    Nat.zero_le (q^2*(∑L:Spot q,(arc S L).card^2))]

end
end Torus.Duplex.Dusk
