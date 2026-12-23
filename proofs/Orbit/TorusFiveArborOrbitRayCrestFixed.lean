import TorusFiveArborOrbitRayCrestCell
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


theorem Pair.coherent (S:Pair F x y P i j) (sub:T⊆rest F y P i j)
    (le:d≤depth F y T l):
    ∀k∈cell F y T l d,∀z u,F.h (k,z,u) ≡ F.h (l,y,0) [ZMOD (2^d:ℕ)]:=by
  induction d with
  | zero=>simp [Int.ModEq]
  | succ d ih=>
    have H:=ih (Nat.le_of_succ_le le)
    have G:=bigCell le
    have B:Bond F (cell F y T l d) (fun _=>True) d:=by
      intro i A _ j C _
      exact (H i.1 A _ _).trans (H j.1 C _ _).symm
    have L:d<a:=Nat.lt_of_lt_of_le (Nat.lt_of_succ_le le) maxDepth
    intro k K z u
    have M:=narrower (Nat.le_succ d) K
    have R:=S.lock ((filter_subset _ _).trans sub) B G L M u 0
    rw [pow_succ]
    have C:=B.matching G L (k,z,u) M trivial
    have D:=B.matching G L (k,y,0) M trivial
    have E:=digitEq (by decide:0<2) (Nat.lt_succ_self d) (mem_filter.mp K).2
    exact advance (H k M z u) (C.trans (R.trans (D.symm.trans E)))

def level (F:Board q a (b+1) t) (y:ZMod 2) (P:ZMod (q^b)) (i j l:Fin t):ℕ:=
  depth F y (rest F y P i j) l

theorem Pair.fixed (S:Pair F x y P i j) (I:l∈rest F y P i j)
    (L:d≤level F y P i j l) (z:ZMod 2) (u:ZMod q):
    F.h (l,z,u) ≡ F.h (l,y,0) [ZMOD (2^d:ℕ)]:=
  S.coherent (Subset.refl _) L l (mem_filter.mpr ⟨I,Int.ModEq.refl _⟩) z u

end
end Torus.Duplex.Ridge.Crest
