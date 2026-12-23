import TorusFiveArborOrbitRayShedLine
namespace Torus.Duplex.Ridge.Peel
open Weighted
open Digits Ovals Finset TwoRows
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section
variable {a b d n t q:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (q^b)} {c f:ZMod q} {r:ZMod (2^a)}
variable [Fact q.Prime]

open Mirror.Spin Strips
variable {S:Finset (ZMod q)} {A B:ZMod q→ZMod q} {s:ZMod 2}


theorem meets_many (H:Unbent B univ) (x y:ZMod q):
    q-1≤2*((univ.erase x).image (fun t=>(B t-y)/(t-x))).card:=by
  let V:=(univ.erase x).image (fun t=>(B t-y)/(t-x))
  have C:univ.erase x⊆V.biUnion (lineSet B x y):=by
    intro w W
    apply mem_biUnion.mpr
    refine ⟨_,mem_image.mpr ⟨w,W,rfl⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    exact (div_mul_cancel₀ _ (sub_ne_zero.mpr (mem_erase.mp W).1)).symm
  have E:=(card_le_card C).trans (card_biUnion_le.trans
    (sum_le_sum (s:=V) (fun m _=>at_most_two H x y m)))
  rw [card_erase_of_mem (mem_univ x),card_univ,ZMod.card,sum_const,smul_eq_mul,
    mul_comm V.card] at E
  exact E

theorem lined {v w:ZMod q} (uv:u≠v) (uw:u≠w)
    (E:(A v-A u)/(v-u)=(B w-A u)/(w-u)):
    det (u,A u) (v,A v) (w,B w)=0:=by
  simp only [det]
  have J:=(div_eq_div_iff (sub_ne_zero.mpr uv.symm) (sub_ne_zero.mpr uw.symm)).mp E
  linear_combination -J

theorem width (H:Unbent A S) (G:Unbent B univ) (Z:Avoids A B S):
    2*S.card≤q+3:=by
  by_cases L:S.Nonempty
  · obtain ⟨u,U⟩:=L
    let a:ZMod q→ZMod q:=fun v=>(A v-A u)/(v-u)
    let b:ZMod q→ZMod q:=fun v=>(B v-A u)/(v-u)
    have I:Set.InjOn a (↑(S.erase u)):=by
      intro v V w W E
      obtain ⟨p,R⟩:=mem_erase.mp V
      obtain ⟨s,T⟩:=mem_erase.mp W
      by_contra ne
      exact H u U v R w T p.symm s.symm ne (lined p.symm s.symm E)
    have D:Disjoint ((S.erase u).image a) ((univ.erase u).image b):=by
      apply disjoint_left.mpr
      intro m M N
      obtain ⟨v,V,rfl⟩:=mem_image.mp M
      obtain ⟨w,W,E⟩:=mem_image.mp N
      obtain ⟨p,R⟩:=mem_erase.mp V
      exact Z u U v R p.symm w (lined p.symm (mem_erase.mp W).1.symm E.symm)
    have T:=card_le_univ ((S.erase u).image a ∪ (univ.erase u).image b)
    rw [card_union_of_disjoint D,card_image_of_injOn I,card_erase_of_mem U,ZMod.card] at T
    have :=meets_many G u (A u)
    unfold b at T
    omega
  rw [not_nonempty_iff_eq_empty.mp L,card_empty];omega

end
end Torus.Duplex.Ridge.Peel
