import TorusFiveArborOrbitRayCrestDuo
namespace Torus.Duplex.Ridge.Crest
open Halo (stash stash_block stash_base stash_disjoint stash_mono stash_old stash_piece Incidence flip match_three)
open Weighted Peel Mirror.Spin Strips
open Digits Ovals Finset TwoRows
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section
variable {a b d n t q:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (q^b)} {c f:ZMod q} {r:ZMod (2^a)}
variable [Fact q.Prime]
variable {h e R s:ℕ} {U V:Finset (ZMod q)} {X Y:ZMod q→ZMod q} {W:Finset (Fin t)}


def blocked (F:Board q a (b+1) t) (y:ZMod 2) (i j l:Fin t):Finset (ZMod q):=
  univ.filter (fun u=>∃k,(k=i ∨ k=j) ∧ ∃v,F.S (l,y,u)=F.S (k,y,v))

def offer (F:Board q a (b+1) t) (x y:ZMod 2) (i j l:Fin t) (p:Fin t×ZMod q):
    Finset (ZMod q):=
  (still F x y i).image (Current.hom p.2
    (if p.1=i then scale F y i j l else 1-scale F y i j l))

theorem Pair.cover (S:Pair F x y P i j) (I:l∈rest F y P i j):
    blocked F y i j l⊆(targets F x y P i j l).biUnion (offer F x y i j l):=by
  intro u U
  obtain ⟨k,K,v,E⟩:=(mem_filter.mp U).2
  have B:F.h (k,y,v) ≡ F.h (l,y,u) [ZMOD (2^a:ℕ)]:=
    (ZMod.intCast_eq_intCast_iff _ _ _).mp E.symm
  have C:aim F y P i j l k v:=(down maxDepth B).trans (S.fixed I (le_refl _) y u)
  refine mem_biUnion.mpr ⟨(k,v),target.mpr ⟨K,S.active I K E,C⟩,?_⟩
  rcases K with G|G
  · subst k
    simpa [offer] using S.project I (.inl rfl) (.inr rfl) S.ne E
  subst k
  simpa [offer,S.ne.symm,S.swap] using S.project I (.inr rfl) (.inl rfl) S.ne.symm E

theorem Pair.charge (S:Pair F x y P i j) (I:l∈rest F y P i j):
    (blocked F y i j l).card≤(targets F x y P i j l).card*(still F x y i).card:=by
  apply le_trans ((card_le_card (S.cover I)).trans card_biUnion_le)
  rw [←smul_eq_mul]
  exact sum_le_card_nsmul _ _ _ (fun _ _=>card_image_le)

end
end Torus.Duplex.Ridge.Crest
