import TorusFiveArborOrbitRayDescend

namespace Torus.OrbitRay
open Finset TangentProof Near Tall Average
open scoped Classical
noncomputable section

variable {p q k d : ℕ} [Fact p.Prime] [Fact q.Prime] {m n r s:ℕ} {I:Type} [Fintype I]  {f:I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable {V:Finset I}

local notation "M" => ZMod m

def slope (f:I→Point) (c:M) (i:I):M:=(f i).1-c*((f i).2:M)
def parcel (f:I→Point) (c x:M):=part univ (slope f c) x
def shadow (p:ℕ) (f:I→Point) (c x:M):=(parcel f c x).image (projection p f)
def noise (m p:ℕ) [NeZero m] [Fact p.Prime] (f:I→Point):=
  univ.biUnion fun c:ZMod m=>univ.biUnion fun x:ZMod m=>singles (shadow p f c x)

variable [NeZero m] (H:Multi m n p d f)
include H

theorem sloping (c x:M):(parcel f c x).card≤p+1 ∧ Arc (shadow p f c x) ∧
    (shadow p f c x).card=(parcel f c x).card:=by
  have E (a:M):=H.section (parcel f c a) (by
    unfold parcel slope
    simpa only [Int.ediv_one] using (tilt (b:=n) f univ 1 (by simp [Int.ModEq]) c a))
  have D:=lost_multi (p:=p) univ (slope f c) (by rw [card_univ];exact H.size)
    (fun z=>(E z).1) x
  change p+1≤(parcel f c x).card+d at D
  exact ⟨(E x).1,(E x).2 (by have :=H.enough;omega)⟩

theorem tilted_cost (c:M):
    (univ.biUnion fun x:M=>singles (shadow p f c x)).card≤(p+1)*(m+d):=by
  apply card_biUnion_le.trans
  have B (x:M):(singles (shadow p f c x)).card≤(p+1)*(p+2-(parcel f c x).card):=by
    obtain ⟨u,v,w⟩:=sloping H c x
    rw [singles_arc v,w]
    exact Nat.mul_le_mul_right _ u
  have E (x:M):p+2-(parcel f c x).card+(parcel f c x).card=p+2:=
    Nat.sub_add_cancel (by have :=(sloping H c x).1;omega)
  have G:=sum_congr (s₁:=univ) rfl (fun x _=>E x)
  rw [sum_add_distrib,show (∑x,(parcel f c x).card)=Fintype.card I by
      unfold parcel; rw [total,card_univ],sum_const,card_univ,ZMod.card,smul_eq_mul] at G
  have C:=sum_le_sum (s:=univ) (fun x _=>B x)
  rw [←mul_sum] at C
  have R:=H.size
  rw [mul_add,mul_one] at R
  rw [mul_add] at G
  exact C.trans (Nat.mul_le_mul_left _ (by omega))

theorem noise_bound:(noise m p f).card≤m*(m+d)*(p+1):=by
  apply card_biUnion_le.trans
  have E:=sum_le_sum (s:=univ) (fun c _=>tilted_cost H c)
  rw [sum_const,card_univ,ZMod.card,smul_eq_mul] at E
  exact E.trans (le_of_eq (by ring))

end
end Torus.OrbitRay
