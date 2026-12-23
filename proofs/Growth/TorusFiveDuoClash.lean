import TorusFiveDuoAgree
namespace Torus.Mirror.Spin.Duo
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}

open Torus.Chord Polynomial
variable {D:Curve p}
local notation "P" => Polynomial (ZMod p)

theorem clash (hp:89≤p) (g:Closed D S T) (r:Closed D V W)
    (dis:Disjoint S V) (out:Disjoint T W) (many:p≤S.card+V.card+2)
    (smallSide:S.card≤V.card) (large:2*V.card≤p+3) (right:2*T.card≤p+3)
    (half:p≤2*V.card+1) (total:S.card+V.card≤p) : False:=by
  have two:2<p:=by omega
  have od:2*(p/2)+1=p:=by
    obtain ⟨k,w⟩:=(Tree.prime p).odd_of_ne_two two.ne'
    omega
  let G:=S.filter (fun t=>(∑x∈S,(secants D T t x).card)≤p+3-2*V.card)
  have size:2<G.card:=rows g r dis out (by omega) (by omega) right half
  obtain ⟨t,ht⟩:=card_pos.mp (by omega:0<G.card)
  have w (x:F) (hx:x∈G) : (wrong S (p/2) (disc D x)).card≤9:=
    nine g two od large half many (mem_filter.mp hx).1 (mem_filter.mp hx).2
  have same (x:F) (hx:x∈G) : disc D x=disc D t:=by
    let B:=wrong S (p/2) (disc D t) ∪ wrong S (p/2) (disc D x)
    have bd:B.card≤18:=(card_union_le _ _).trans ((Nat.add_le_add (w t ht) (w x hx)).trans (by decide))
    apply agree (S:=B) (T:=S) two od (quad_degree _ _) (quad_degree _ _) (quad_monic _ _)
      (quad_monic _ _) (square_free two (g.left t (mem_filter.mp ht).1)) _ (by omega) (by omega)
    intro y hy
    simp only [B,mem_union,wrong,mem_filter,mem_univ,true_and,ne_eq,not_or,not_not] at hy
    exact hy
  have c:=disc_copies D.a D.b D.c t G
  change (G.filter (fun x=>disc D x=disc D t)).card≤2 at c
  rw [filter_true_of_mem same] at c
  omega

#print axioms clash

end
end Torus.Mirror.Spin.Duo
