import TorusFiveArborOrbitRayNoise

namespace Torus.OrbitRay
open Finset TangentProof Near Tall Average
open scoped Classical
noncomputable section

variable {p q k d : ℕ} [Fact p.Prime] [Fact q.Prime] {m n r s:ℕ} {I:Type} [Fintype I]  {f:I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable {V:Finset I}

local notation "M" => ZMod m

variable [NeZero m] (H:Multi m n p d f)
include H

theorem calm_view (L:Focal p) (e:L∉noise m p f):Calm m (view univ f L) f:=by
  intro c a
  have E:L∉singles (shadow p f (c:M) (a:M)):=fun h=>e (mem_biUnion.mpr
    ⟨c,mem_univ _,mem_biUnion.mpr ⟨a,mem_univ _,h⟩⟩)
  obtain ⟨_,u,v⟩:=sloping H (c:M) (a:M)
  have D:=arc_beam_even u L E
  rw [shadow,scan_size _ _ _ v,parcel,part,view_filter] at D
  unfold tiltLoad
  have B:(view univ f L).filter (fun i=>(f i).1-c*(f i).2 ≡ a [ZMOD m])=
      (view univ f L).filter (fun i=>slope f (c:M) i=a):=by
    apply filter_congr
    intro i _
    rw [←ZMod.intCast_eq_intCast_iff,Int.cast_sub,Int.cast_mul,slope]
  rwa [B]

theorem parity_along (ho:2<q) (R:r*q^k=m) {a a':ℤ} (e:a ≡ a' [ZMOD r]) (b:ℤ):
    singles (apartSet (band m q p f a b) (band m q p f a' b))⊆noise m p f:=by
  have hr:0<r:=by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_mul] at R
    exact NeZero.ne m R.symm
  intro L h
  by_contra no
  apply single_odd L h
  rw [band_scan H,band_scan H]
  have C:=calm_view H L no
  rw [←R] at C ⊢
  exact C.same hr ho e b

theorem all_projections (ho:2<q) (R:r*q^k=m) {a a':ℤ} (e:a ≡ a' [ZMOD r]) (b:ℤ):
    let w:=(apartSet (band m q p f a b) (band m q p f a' b)).card
    w*(p+2-w)≤m*(m+d)*(p+1):=by
  exact (singles_lower _).trans ((card_le_card (parity_along H ho R e b)).trans (noise_bound H))

end
end Torus.OrbitRay
