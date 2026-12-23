import TorusFiveArborOrbitRayProbes

namespace Torus.OrbitRay
open Finset TangentProof Near Tall Average
open scoped Classical
noncomputable section

variable {p q k d : ℕ} [Fact p.Prime] [Fact q.Prime] {I:Type} {f:I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable {S A B:Finset (XY p)} {x y:XY p} {s:Option (ZMod p)}

variable {m:ℤ} {V:Finset I}

structure Panel (q p d :ℕ) [Fact (Nat.Prime q)] (V:Finset I) (f:I→Point) (m:ℤ):Prop where
  size:q*(p+1)≤V.card+d
  lines:∀c e:ZMod q,(slab V f m c e).card≤p+1 ∧
    Arc ((slab V f m c e).image (projection p f)) ∧
    ((slab V f m c e).image (projection p f)).card=(slab V f m c e).card

theorem panel [Fintype I] (h:Grid q p k d f) (lo:q*(p+1)≤V.card+d)
    (same:∀i∈V,∀j∈V,(f i).2 ≡ (f j).2 [ZMOD m]):Panel q p d V f m:=by
  constructor
  · exact lo
  intro c e
  have B (z:Q):=h.section (slab V f m c z) (tilt f V m same c z)
  have L:p+1≤(slab V f m c e).card+d:=
    lost (p:=p) V (fun i=>base q f i-c*step q f m i) lo (fun z=>(B z).1) e
  exact ⟨(B e).1,(B e).2 (by have :=h.enough;omega)⟩

theorem panel_top [Fintype I] (h:Grid q p k d f):Panel q p d univ f 1:=
  panel h (by rw [card_univ]; exact h.size) (by simp [Int.ModEq])

variable (H:Panel q p d V f m)
include H
omit [Fact p.Prime]

theorem Panel.close (x r c:Q):
    (lane V f m x r c).card≤p+1 ∧ Arc (track p V f m x r c) ∧
    (track p V f m x r c).card=(lane V f m x r c).card ∧ p+1≤(lane V f m x r c).card+d:=by
  obtain ⟨a,b,t⟩:=H.lines c (x-c*r)
  exact ⟨a,b,t,lost (p:=p) V (fun i=>base q f i-c*step q f m i) H.size
    (fun z=>(H.lines c z).1) (x-c*r)⟩

theorem Panel.tiles (x r:Q):(tile p V f m x r).card=(block V f m x r).card:=by
  have a:Set.InjOn (projection p f) ↑(lane V f m x r 0):=
    card_image_iff.mp (H.close x r 0).2.2.1
  apply card_image_of_injOn
  apply a.mono
  intro i hi
  obtain ⟨hv,hx,_⟩:=mem_filter.mp (show i∈block V f m x r from hi)
  exact mem_part.mpr ⟨hv,by simp [hx]⟩

theorem Panel.diff (x y r:Q):
    (tile p V f m x r).card≤(tile p V f m y r).card+d:=by
  rw [H.tiles,H.tiles]
  have B:=probe_balance V f m x y r
  have S:=sum_le_sum (s:=univ) (fun c _=>show (lane V f m x r c).card ≤ (lane V f m y r c).card+d
    from (H.close x r c).1.trans (H.close y r c).2.2.2)
  rw [sum_add_distrib,sum_const,card_univ,ZMod.card,smul_eq_mul] at S
  apply Nat.le_of_mul_le_mul_left _ (Tree.prime q).pos
  rw [mul_add]
  omega

end
end Torus.OrbitRay
