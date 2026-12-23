import TorusFiveArborOrbitRayCrestFixed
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


def aim (F:Board q a (b+1) t) (y:ZMod 2) (P:ZMod (q^b)) (i j l k:Fin t)
    (u:ZMod q):Prop:=F.h (k,y,u) ≡ F.h (l,y,0) [ZMOD (2^level F y P i j l:ℕ)]

def targets (F:Board q a (b+1) t) (x y:ZMod 2) (P:ZMod (q^b)) (i j l:Fin t):
    Finset (Fin t×ZMod q):=
  ({i,j}×ˢ(still F x y i)ᶜ).filter (fun p=>aim F y P i j l p.1 p.2)

theorem target : (k,v)∈targets F x y P i j l ↔
    (k=i ∨ k=j) ∧ v∈(still F x y i)ᶜ ∧ aim F y P i j l k v:=by
  simp only [targets,mem_filter,mem_product,mem_insert,mem_singleton,and_assoc]

theorem multiplicity (F:Board q a (b+1) t) (y:ZMod 2) (P:ZMod (q^b)) (i j k:Fin t)
    (u:ZMod q):((rest F y P i j).filter (fun l=>aim F y P i j l k u)).card≤2:=by
  let T:=rest F y P i j
  let V:=T.filter (fun l=>aim F y P i j l k u)
  by_cases E:V.Nonempty
  · obtain ⟨l,L,G⟩:=exists_min_image V (level F y P i j) E
    apply le_trans _ (smallCell (F:=F) (y:=y) (T:=T) (l:=l))
    apply card_le_card
    intro m M
    have H:=down (G m M) (mem_filter.mp M).2
    exact mem_filter.mpr ⟨(mem_filter.mp M).1,H.symm.trans (mem_filter.mp L).2⟩
  change V.card≤2
  rw [not_nonempty_iff_eq_empty.mp E]
  simp

theorem space (F:Board q a (b+1) t) (x y:ZMod 2) (P:ZMod (q^b)) (i j:Fin t):
    ∑l∈rest F y P i j,(targets F x y P i j l).card≤4*((still F x y i)ᶜ).card:=by
  let B:=({i,j}:Finset (Fin t))×ˢ(still F x y i)ᶜ
  trans ∑p∈B,((rest F y P i j).filter (fun l=>aim F y P i j l p.1 p.2)).card
  · apply le_of_eq
    simp only [targets,card_filter]
    exact sum_comm
  trans B.card*2
  · rw [←smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ (fun p _=>multiplicity _ _ _ _ _ _ _)
  rw [show B.card=({i,j}:Finset (Fin t)).card*((still F x y i)ᶜ).card from card_product _ _]
  have C:({i,j}:Finset (Fin t)).card≤2:=card_le_two
  nlinarith

end
end Torus.Duplex.Ridge.Crest
