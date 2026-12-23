import TorusFiveArborOrbitRayShedFork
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


def Unbent (A:ZMod q→ZMod q) (S:Finset (ZMod q)):Prop:=
  ∀u∈S,∀v∈S,∀w∈S,u≠v→u≠w→v≠w→
    det (u,A u) (v,A v) (w,A w)≠0

def Avoids (A B:ZMod q→ZMod q) (S:Finset (ZMod q)):Prop:=
  ∀u∈S,∀v∈S,u≠v→∀w,det (u,A u) (v,A v) (w,B w)≠0

theorem unbent (H:Arc (Parabola.graph A)):Unbent A univ:=by
  intro u _ v _ w _ a b c
  have K (z:ZMod q):Parabola.pt A z∈Parabola.graph A:=mem_image.mpr ⟨z,mem_univ _,rfl⟩
  apply H _ (K u) _ (K v) _ (K w)
  · exact fun E=>a (congrArg Prod.fst E)
  · exact fun E=>b (congrArg Prod.fst E)
  exact fun E=>c (congrArg Prod.fst E)

def lineSet (B:ZMod q→ZMod q) (x y m:ZMod q):=
  univ.filter (fun t=>B t-y=m*(t-x))

theorem at_most_two (H:Unbent B univ) (x y m:ZMod q):
    (lineSet B x y m).card≤2:=by
  by_contra! L
  obtain ⟨u,U⟩:=card_pos.mp (by omega:0<(lineSet B x y m).card)
  have Z:1<((lineSet B x y m).erase u).card:=by rw [card_erase_of_mem U];omega
  obtain ⟨v,V,w,W,ne⟩:=one_lt_card.mp Z
  obtain ⟨p,R⟩:=mem_erase.mp V
  obtain ⟨s,T⟩:=mem_erase.mp W
  have P:=(mem_filter.mp U).2
  have Q:=(mem_filter.mp R).2
  have D:=(mem_filter.mp T).2
  apply H u (mem_univ _) v (mem_univ _) w (mem_univ _) p.symm s.symm ne
  simp only [det]
  linear_combination (w-v)*P + (u-w)*Q + (v-u)*D

end
end Torus.Duplex.Ridge.Peel
