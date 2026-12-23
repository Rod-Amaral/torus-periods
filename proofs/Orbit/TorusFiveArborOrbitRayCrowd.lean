import TorusFiveArborOrbitRayMany

namespace Torus.OrbitRay
open Finset TangentProof Near Tall Average
open scoped Classical
noncomputable section

variable {p q k d : ℕ} [Fact p.Prime] [Fact q.Prime] {m n r s:ℕ} {I:Type} [Fintype I]  {f:I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable {V:Finset I}

local notation "M" => ZMod m

open Ovals

def crowd (m p d:ℕ) (f:I→Point):Prop:=
  ∃q:ℕ,Nat.Prime q ∧ q∣m ∧ ∃a b:ℤ, p+2≤2*loadAt m q univ f a b + 2*(m*(m+d))

omit [Fact p.Prime] in
theorem spread_or_crowd (odd:¬2∣m) (f:I→Point): distributed m p d f ∨ crowd m p d f:=by
  by_cases z:crowd m p d f
  · exact Or.inr z
  left
  intro q hq dv
  constructor
  · have :=hq.two_le
    exact lt_of_le_of_ne this (fun e=>odd (e.symm ▸ dv))
  exact fun a b=>lt_of_not_ge fun g=>z ⟨q,hq,dv,a,b,g⟩

theorem transfer_or_crowd (H:Multi m n p d f) (hm:2≤m) (hn:0<n) (odd:¬2∣m):
    Universal m n (p+1-lossAcross m d) ∨ crowd m p d f:=by
  have:NeZero m:=⟨by omega⟩
  rcases spread_or_crowd (p:=p) (d:=d) odd f with g|g
  · exact Or.inl ((many_labels H g hm).universal (by omega) hn)
  exact Or.inr g

theorem power_or_crowd {a:ℕ} (H:Multi (q^a) (q^k) p d f) (ha:0<a)
    (ho:2<q) (range:Linear.Range q p)
    (gap:q^(Nat.clog q (p+1)-1)+lossAcross (q^a) d<p+1):
    tau (q^a*p) (q^k*p)=q^a*(p+1) ∨ crowd (q^a) p d f:=by
  have hq:=Tree.prime q
  have hm:2≤q^a:=hq.two_le.trans (Nat.le_self_pow ha.ne' _)
  have no:¬2∣q^a:=fun e=>ho.ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp
    (Nat.prime_two.dvd_of_dvd_pow e))
  have:NeZero (q^a):=⟨by omega⟩
  rcases spread_or_crowd (p:=p) (d:=d) no f with g|g
  · left
    have z:=(Tall.label_capacity (a:=a) (k:=k) (t:=p+1-lossAcross (q^a) d) hq ha
      (by have :=Nat.pow_pos hq.pos (n:=Nat.clog q (p+1)-1);omega)).mp (many_labels H g hm)
    have c:Nat.clog q (p+1)≤Nat.clog q (p+1-lossAcross (q^a) d):=by
      by_contra! e
      have :=(Nat.clog_le_iff_le_pow hq.one_lt (x:=p+1-lossAcross (q^a) d)
        (y:=Nat.clog q (p+1)-1)).mp (by omega)
      omega
    exact (Linear.sharp hq ha (Tree.prime p) range k).mpr
      ((Nat.add_le_add_left (Nat.sub_le_sub_right c 1) _).trans z)
  exact Or.inr g

end
end Torus.OrbitRay
