import TorusFiveArborOrbitRayTravel

namespace Torus.OrbitRay
open Finset TangentProof Near Tall Average
open scoped Classical
noncomputable section

variable {p q k d : ℕ} [Fact p.Prime] [Fact q.Prime] {m n r s:ℕ} {I:Type} [Fintype I] {f:I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable {S A B:Finset (XY p)} {x y:XY p}

def excluded (m p q:ℕ) (f:I→Point):Finset (XY p):=
  if u:q≠0 ∧ m/q≠0 then
    have:NeZero q:=⟨u.1⟩
    have:NeZero (m/q):=⟨u.2⟩
    disputes p q (m/q) f
  else ∅

def OpenDigits (m p d:ℕ) (f:I→Point):Prop:=
  ∀q:ℕ,∀[Fact (Nat.Prime q)],q∣m→2<q ∧ q<p ∧ Light q p d (m/q) f

def globalLoss (m d:ℕ):=d+∑q∈m.primeFactors,toll q*(d+m/q*2)

variable [NeZero m] (H:Multi m n p d f) (hn:0<n) (sq:Squarefree m)
    (wide:OpenDigits m p d f)
include H hn sq wide

theorem excluded_control (dv:q∣m):
    (excluded m p q f).card≤toll q*(d+m/q*2) ∧
    ¬q∣m/q ∧ ∀z:XY p,z∉excluded m p q f→
      Stays (fun x:ℕ=>z∈scene p f (x:ZMod m)) (m/q):=by
  obtain ⟨O,L,W⟩:=wide q dv
  have Pq:=Tree.prime q
  let r:=m/q
  let s:=ordCompl[q] n
  let k:=n.factorization q
  have R:r*q=m:=Nat.div_mul_cancel dv
  have Y:s*q^k=n:=by rw [mul_comm];exact Nat.ordProj_mul_ordCompl_eq_self n q
  have B:r.Coprime q:=Nat.coprime_of_squarefree_mul (R.symm ▸ sq)
  have D:(r*s).Coprime q:=B.mul_left (Nat.coprime_ordCompl Pq hn.ne').symm
  have rn:r≠0:=by intro e;rw [e,zero_mul] at R;exact NeZero.ne m R.symm
  have:NeZero r:=⟨rn⟩
  rw [excluded,dite_eq_left (show q≠0 ∧ m/q≠0 from ⟨Pq.ne_zero,rn⟩)]
  refine ⟨?_,fun g=>Pq.not_dvd_one (B.gcd_eq_one ▸ Nat.dvd_gcd g (dvd_refl q)),?_⟩
  · rw [←R,←Y] at H
    exact disputes_cost H (D.mul_right (D.pow_right k)) L O W
  intro z hz
  change Stays (fun x:ℕ=>z∈scene p f (x:ZMod m)) r
  have J:=travel B z hz
  rwa [R] at J

end
end Torus.OrbitRay
