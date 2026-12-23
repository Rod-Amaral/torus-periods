import TorusFiveArborOrbitRaySingles

namespace Torus.OrbitRay
open Finset TangentProof Near Tall Average
open scoped Classical
noncomputable section

variable {p q k d : ℕ} [Fact p.Prime] [Fact q.Prime] {I:Type} {f:I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable {S A B:Finset (XY p)} {x y:XY p} {s:Option (ZMod p)}

variable {m:ℤ} {V:Finset I}

def block (V:Finset I) (f:I→Point) (m:ℤ) (x r:Q):=
  V.filter fun i=>base q f i=x ∧ step q f m i=r

def lane (V:Finset I) (f:I→Point) (m:ℤ) (x r c:Q):=
  slab V f m c (x-c*r)

def tile (p:ℕ) (V:Finset I) (f:I→Point) (m:ℤ) (x r:Q):=
  (block V f m x r).image (projection p f)

def track (p:ℕ) (V:Finset I) (f:I→Point) (m:ℤ) (x r c:Q):=
  (lane V f m x r c).image (projection p f)

theorem one_probe (x r a b:Q):
    ∑ c:Q,(if a-c*b=x-c*r then 1 else 0 : ℕ)=
      q*(if a=x ∧ b=r then 1 else 0)+(if b≠r then 1 else 0):=by
  by_cases e:b=r
  · rw [e]
    simp [ZMod.card]
  have E (c:Q):a-c*b=x-c*r ↔ c=(a-x)/(b-r):=by
    rw [eq_div_iff (sub_ne_zero.mpr e)]
    constructor <;> intro H <;> linear_combination -H
  simp [E,e]

theorem probes (V:Finset I) (f:I→Point) (m:ℤ) (x r:Q):
    ∑ c:Q,(lane V f m x r c).card=q*(block V f m x r).card+
      (V.filter fun i=>step q f m i≠r).card:=by
  simp only [lane,slab,block,part,card_filter]
  rw [sum_comm]
  change ∑i∈V,∑c:Q,(if base q f i-c*step q f m i=x-c*r then 1 else 0 : ℕ)=_
  simp_rw [one_probe x r]
  rw [sum_add_distrib,←mul_sum]

theorem probe_balance (V:Finset I) (f:I→Point) (m:ℤ) (x y r:Q):
    (∑ c:Q,(lane V f m x r c).card)+q*(block V f m y r).card=
    (∑ c:Q,(lane V f m y r c).card)+q*(block V f m x r).card:=by
  rw [probes,probes]
  omega

end
end Torus.OrbitRay
