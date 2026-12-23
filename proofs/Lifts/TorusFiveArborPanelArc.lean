import TorusFiveArborPanelSlope
namespace Torus.Chain.Panel
open Finset Torus.Tree Torus.Pencil Torus.Square
open scoped Classical
variable {p n t d : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i j k x y w r a b c : ZMod p}

variable {f g : ZMod p → ZMod p} {S T:Finset (ZMod p)}

def Band (d:ℕ) (z:ℕ→ℤ) (i:ZMod p) (S:Finset (ZMod p)) (f:ZMod p→ZMod p) :=
  ∀ x∈S,∀ y∈S, Hits (d+1) (entry z i y-entry z i x) (f y-f x)

theorem Band.paid (B:Band d z i S f) (X:x∈S) (Y:y∈S) (N:y≠x) (Q:slope f x y=r) :
    pay d r z i x i y=p := by
  apply inside N
  rw [← (div_eq_iff (sub_ne_zero.mpr N)).mp Q]
  exact B x X y Y

theorem Band.unique (B:Band d z i S f) (H:Feasible p 2 n z) (X:x∈S) (Y:y∈S) (W:w∈S)
    (N:y≠x) (M:w≠x) (R:r≠0) (Q:slope f x y=r) (P:slope f x w=r) : y=w := by
  by_contra J
  have K:=within H R d i x J
  rw [B.paid X Y N Q,B.paid X W M P] at K
  have:=(prime p).pos
  omega

theorem Band.varies (B:Band d z i univ f) (H:Feasible p 2 n z) (V:Active f) (R:r≠0) :
    ∃x w, w≠x ∧ Hits (d+1) (entry z i w-entry z i x) (r*(w-x)) := by
  have I (u:ZMod p) : Set.InjOn (slope f u) ↑(outside f u) := by
    intro v hv w hw E
    have M: f v≠f u := (mem_filter.mp hv).2
    have N: f w≠f u := (mem_filter.mp hw).2
    have F:=ne_of_apply_ne f N
    exact B.unique H (mem_univ _) (mem_univ _) (mem_univ _) (ne_of_apply_ne f M) F
      (div_ne_zero (sub_ne_zero.mpr N) (sub_ne_zero.mpr F)) E rfl
  obtain ⟨u,v,Y,E⟩:=all_slopes V I R
  have N:=ne_of_apply_ne f (mem_filter.mp Y).2
  refine ⟨u,v,N,?_⟩
  rw [←(div_eq_iff (sub_ne_zero.mpr N)).mp E]
  exact B u (mem_univ _) v (mem_univ _)

theorem Band.even (B:Band d z i univ f) (H:Feasible p 2 n z) (O:2<p) (I:Function.Injective f) :
    False := by
  have one (u) : (part f u).card ≤ 1 :=
    card_le_one.mpr fun _ X _ Y=> I ((mem_part.mp X).trans (mem_part.mp Y).symm)
  have cap (r u:ZMod p) : (part (shear f r) u).card ≤ 2 := by
    by_cases R:r=0
    · rw [R,show shear f 0 = f by ext x; simp [shear]]
      exact (one u).trans (by decide)
    have E: ((part (shear f r) u).erase u).card≤1 := by
      apply card_le_one.mpr
      intro x X y Y
      obtain ⟨N,K⟩:=mem_erase.mp X
      obtain ⟨M,L⟩:=mem_erase.mp Y
      exact B.unique H (mem_univ _) (mem_univ _) (mem_univ _) N M R
        ((shear_slope N).mp (mem_part.mp K)) ((shear_slope M).mp (mem_part.mp L))
    rw [card_erase_of_mem (mem_part.mpr rfl)] at E
    omega
  have J:=arc_repeats O f cap
  obtain ⟨u,U⟩:=card_pos.mp (show 0<(repeated f).card by omega)
  exact (one u).not_gt (by rw [(mem_filter.mp U).2];decide)

end Torus.Chain.Panel
