import TorusFiveArborOrbitRayBeams

namespace Torus.OrbitRay
open Finset TangentProof Near Tall Average
open scoped Classical
noncomputable section

variable {p q k d : ℕ} [Fact p.Prime] [Fact q.Prime] {I:Type} {f:I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable {S A B:Finset (XY p)} {x y:XY p} {s:Option (ZMod p)}

variable {m:ℤ} {V:Finset I}

def apartSet (A B:Finset (XY p)):= A\B ∪ B\A

omit [Fact p.Prime] in
theorem apart_count (A B:Finset (XY p)):
    (apartSet A B).card + 2*(A∩B).card=A.card+B.card:=by
  have P₁:=card_sdiff_add_card_inter A B
  have P₂:=card_sdiff_add_card_inter B A
  rw [inter_comm B] at P₂
  have D:Disjoint (A\B) (B\A):=by
    exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_sdiff.mp h').1
  rw [apartSet,card_union_of_disjoint D]
  omega

theorem single_odd (L:Focal p) (h:L∈singles (apartSet A B)):
    ¬2∣(scan A L).card+(scan B L).card:=by
  have e:scan (apartSet A B) L=apartSet (scan A L) (scan B L):=by
    ext x
    simp only [apartSet,mem_scan,mem_union,mem_sdiff]
    tauto
  have z:=(mem_filter.mp h).2
  rw [e] at z
  rw [←apart_count,z]
  omega

theorem arc_beam_even (h:Arc A) (L:Focal p) (no:L∉singles A):
    2∣(scan A L).card:=by
  have v:=(scan_le_two h L)
  simp only [singles,mem_filter,mem_univ,true_and] at no
  omega

theorem odd_balance {a b k n t:ℕ} (ht:¬2∣t) (e:k+t*b=n+t*a)
    (hk:2∣k) (hn:2∣n):2∣a+b:=by
  have r:2∣t*(a+b):=by rw [mul_add];omega
  exact (Nat.prime_two.dvd_mul.mp r).resolve_left ht

variable (H:Panel q p d V f m)
include H

theorem Panel.trace (ho:2<q) (x y r:Q):
    singles (apartSet (tile p V f m x r) (tile p V f m y r)) ⊆
      univ.biUnion (fun c:Q=> singles (track p V f m x r c) ∪ singles (track p V f m y r c)):=by
  intro L h
  by_contra no
  simp only [mem_biUnion,mem_univ,true_and,mem_union,not_exists,not_or] at no
  have odd:¬2∣q:=fun e=>ho.ne (((Nat.prime_dvd_prime_iff_eq Nat.prime_two (Tree.prime q)).mp e))
  exact single_odd L h (odd_balance odd (H.beam_balance x y r L)
    (dvd_sum fun c _=>arc_beam_even (H.close x r c).2.1 L (no c).1)
    (dvd_sum fun c _=>arc_beam_even (H.close y r c).2.1 L (no c).2))

end
end Torus.OrbitRay
