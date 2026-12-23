import TorusFiveArborOrbitRayDisputes

namespace Torus.OrbitRay
open Finset TangentProof Near Tall Average
open scoped Classical
noncomputable section

variable {p q k d : ℕ} [Fact p.Prime] [Fact q.Prime] {m n r s:ℕ} {I:Type} [Fintype I] {f:I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable {S A B:Finset (XY p)} {x y:XY p}

def Light (q p d r:ℕ) [Fact (Nat.Prime q)] (f:I→Point):Prop:=
  ∀z:ZMod r,∀u,¬heavy q p d univ (fun i:stripe f z=>f i) 1 u

variable [NeZero r] (H:Multi (r*q) (s*q^k) p d f) (C:(r*s).Coprime (q*q^k))
include H C

theorem stripe_sum :∑z:ZMod r,stripeLoss p q f z≤d:=by
  have E (z:ZMod r):stripeLoss p q f z+(part univ (base r f) z).card=q*(p+1):=
    Nat.sub_add_cancel (H.stripe_le C z)
  have J:=sum_congr (s₁:=univ) rfl (fun z _=>E z)
  rw [sum_add_distrib,total,card_univ,sum_const,card_univ,ZMod.card,smul_eq_mul] at J
  have G:=H.size
  rw [mul_assoc] at G
  omega

theorem tight_grid (lt:q<p) (z:ZMod r):
    Grid q p k (stripeLoss p q f z) (fun i:stripe f z=>f i) ∧ stripeLoss p q f z≤d:=by
  have G:=H.subgrid C lt z
  have e:=G.size
  rw [Fintype.card_coe] at e
  have l:stripeLoss p q f z≤d:=by unfold stripeLoss;omega
  refine ⟨⟨lt,G.cap,?_,by have :=H.enough;omega⟩,l⟩
  rw [Fintype.card_coe]
  unfold stripeLoss
  omega

theorem disputes_cost (lt:q<p) (ho:2<q) (L:Light q p d r f):
    (disputes p q r f).card≤toll q*(d+r*2):=by
  apply card_biUnion_le.trans
  have D (z:ZMod r):
      (disputed p q (fun i:stripe f z=>f i)).card≤toll q*(stripeLoss p q f z+2):=by
    obtain ⟨G,E⟩:=tight_grid H C lt z
    exact dispute_count G ho (no_heavy (L z) E)
  have E:=sum_le_sum (s:=univ) (fun z _=>D z)
  rw [←mul_sum,sum_add_distrib,sum_const,card_univ,ZMod.card,smul_eq_mul] at E
  exact E.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (stripe_sum H C) _))

omit H C [Fact p.Prime] in
theorem travel (B:r.Coprime q) (z:XY p) (e:z∉disputes p q r f):
    Stays (fun x:ℕ=>z∈scene p f (x:ZMod (r*q))) r:=by
  intro x y g
  have E:=(ZMod.natCast_eq_natCast_iff x y r).mpr g
  dsimp only
  rw [←view_eq B x (x:ZMod r) rfl,←view_eq B y (x:ZMod r) E.symm]
  let w (i:stripe f (x:ZMod r)):=f i
  have o:z∉disputed p q w:=fun h=>e (mem_biUnion.mpr ⟨_,mem_univ _,h⟩)
  exact (undisputed w z o (y:Q)).mpr ∘ (undisputed w z o (x:Q)).mp

end
end Torus.OrbitRay
