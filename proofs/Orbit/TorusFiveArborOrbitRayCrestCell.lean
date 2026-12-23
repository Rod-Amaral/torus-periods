import TorusFiveArborOrbitRayCrestFreeze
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


def cell (F:Board q a (b+1) t) (y:ZMod 2) (T:Finset (Fin t)) (l:Fin t) (d:ℕ):Finset (Fin t):=
  T.filter (fun k=>F.h (k,y,0) ≡ F.h (l,y,0) [ZMOD (2^d:ℕ)])

omit [Fact q.Prime] in
theorem down {m n:ℤ} (le:d≤e) (H:m≡n [ZMOD (2^e:ℕ)]):m≡n [ZMOD (2^d:ℕ)]:=
  H.of_dvd (by exact_mod_cast pow_dvd_pow (2:ℕ) le)

theorem narrower (le:d≤e):cell F y T l e⊆cell F y T l d:=
  fun _ I=>mem_filter.mpr ⟨(mem_filter.mp I).1,down le (mem_filter.mp I).2⟩

theorem finish (F:Board q a (b+1) t) (y:ZMod 2) (T:Finset (Fin t)) (l:Fin t):
    (cell F y T l a).card≤2:=by
  have E:cell F y T l a⊆{l}:=by
    intro k I
    refine mem_singleton.mpr (F.bin_inj (x:=y) (y:=y+1) (by simp) 0 ?_)
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr (mem_filter.mp I).2
  exact (card_le_card E).trans (by simp)

theorem terminal (F:Board q a (b+1) t) (y:ZMod 2) (T:Finset (Fin t)) (l:Fin t):
    ∃d,(cell F y T l d).card≤2:=⟨a,finish _ _ _ _⟩

def depth (F:Board q a (b+1) t) (y:ZMod 2) (T:Finset (Fin t)) (l:Fin t):ℕ:=
  Nat.find (terminal F y T l)

theorem maxDepth : depth F y T l≤a:=Nat.find_min' (terminal _ _ _ _) (finish _ _ _ _)

theorem smallCell : (cell F y T l (depth F y T l)).card≤2:=Nat.find_spec (terminal _ _ _ _)

theorem bigCell (H:d<depth F y T l):3≤(cell F y T l d).card:=
  Nat.lt_of_not_ge (Nat.find_min (terminal F y T l) H)

end
end Torus.Duplex.Ridge.Crest
