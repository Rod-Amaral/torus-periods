import TorusFiveArborOrbitRayChartFour
namespace Torus.OrbitRay
open Finset Polynomial
open scoped Classical
noncomputable section
variable {R : Type} [CommRing R] {w v c : ℕ→R} {d s p a b n j r : ℕ}

variable [Fact p.Prime]
local notation "K" => ZMod p
local notation "Pt" => XY p
variable {F G W X₀:XY p→ZMod p} {O j₀ u v:XY p} {S:Finset (XY p)} {k h m:ℕ}
open ArcGap TangentProof Interp
variable {I:Type} [Fintype I] {U:I→XY p} {T:Tangents S d}
variable {f g:ℕ→(ZMod p)[X]} {A B:(ZMod p)[X]}

variable {R₀ T₀:Finset (XY p)}

theorem Closed.on_only (A:Closed R₀) (Q:Quadratic R₀ O) (Y:O∈R₀)
    (H:Q.on u):u∈R₀:=by
  let T:=insert u R₀
  have B (x) (h:x∈T):Q.on x:=(mem_insert.mp h).elim (fun e=>e.symm ▸ H) (Q.eq x)
  have D:=Q.arc B
  have E:O∈T:=mem_insert_of_mem Y
  have F₁ (x) (h:x∈T.erase O):Q.W x≠0:=Q.unit (B _ (mem_erase.mp h).2) (mem_erase.mp h).1
  have J:Set.InjOn (fun x=>Q.X x/Q.W x) ↑(T.erase O):=fun _ h _ g=>Q.frame.inject D E F₁ h g
  have U₁:=card_le_univ ((T.erase O).image fun x=>Q.X x/Q.W x)
  rw [card_image_of_injOn J,card_erase_of_mem E,ZMod.card] at U₁
  exact A.close _ D (subset_insert ..) (by omega) (mem_insert_self ..)

theorem Closed.four (A:Closed S) (B:Closed R₀) (L:p+1≤S.card+d)
    (M:p+1≤R₀.card+d) (D:129*d+257≤p) (V:S≠R₀):
    (S∩R₀).card≤4:=by
  by_contra! h
  have Z:¬S⊆R₀:=fun e=>V (Subset.antisymm e (A.close _ B.arc e B.hi))
  obtain ⟨O,Y,F₁⟩:=not_subset.mp Z
  obtain ⟨C,E⟩:=A.all O Y
  have R:=B.hi
  have U:=linear_conic B.arc R (d:=p+2-R₀.card) (by omega) (by omega)
  obtain ⟨x,H⟩:=card_pos.mp (show 0<R₀.card by omega)
  obtain ⟨Q⟩:=curve_quadratic B.arc R (by omega) U x H
  have K₁:=chart_four C Q (by rwa [E]) h
  have X₁:S.erase O⊆S∩R₀:=by
    intro w e
    obtain ⟨U₁,G⟩:=mem_erase.mp e
    exact mem_inter.mpr ⟨G,B.on_only Q H (K₁ w G (by rwa [E]))⟩
  have I:=B.overlap (by omega) A.arc A.hi (by omega) Z
  rw [inter_comm] at I
  have K₂:=card_le_card X₁
  rw [card_erase_of_mem Y] at K₂
  omega

end
end Torus.OrbitRay
