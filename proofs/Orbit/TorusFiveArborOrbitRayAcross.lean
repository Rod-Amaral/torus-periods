import TorusFiveArborOrbitRayControls

namespace Torus.OrbitRay
open Finset TangentProof Near Tall Average
open scoped Classical
noncomputable section

variable {p q k d : ℕ} [Fact p.Prime] [Fact q.Prime] {m n r s:ℕ} {I:Type} [Fintype I]  {f:I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable {V:Finset I}

local notation "M" => ZMod m

def distributed (m p d:ℕ) (f:I→Point):Prop:=
  ∀q:ℕ,Nat.Prime q→q∣m→2<q ∧ Sparse m q p d f

def horizon (m d:ℕ):=∑q∈m.primeFactors,q*(m*(m+d))

def lossAcross (m d:ℕ):=d/2+(m-1)*horizon m d

variable [NeZero m] (H:Multi m n p d f) (G:distributed m p d f)
include H G

theorem across (x y:M):
    (scene p f x\scene p f y).card+(scene p f y\scene p f x).card≤2*horizon m d:=by
  let W (a:ℕ):=scene p f (a:M)
  have first:Controls W m 0:=by
    intro a b e
    unfold W
    rw [(ZMod.natCast_eq_natCast_iff a b m).mpr e]
    simp [apartSet]
  have D (q:ℕ) (hq:Nat.Prime q) (dv:q∣m):
      ∃r,¬q∣r ∧ Controls W r (2*(q*(m*(m+d)))):=by
    have:Fact (Nat.Prime q):=⟨hq⟩
    obtain ⟨O,S⟩:=G q hq dv
    have C:¬q∣ordCompl[q] m:=hq.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl hq (NeZero.ne m))
    have R:ordCompl[q] m*q^m.factorization q=m:=by
      rw [mul_comm]
      exact Nat.ordProj_mul_ordCompl_eq_self m q
    exact ⟨_,C,stride H O R S⟩
  have B:=first.combine (fun q=>2*(q*(m*(m+d)))) D (NeZero.pos m) x.val y.val (by simp [Nat.ModEq,Nat.mod_one])
  simp only [W,ZMod.natCast_zmod_val,←mul_sum] at B
  rw [apartSet,card_union_of_disjoint] at B
  · exact B
  exact disjoint_left.mpr fun _ h h'=>(mem_sdiff.mp h).2 (mem_sdiff.mp h').1

end
end Torus.OrbitRay
