import TorusFiveArborLevelAgree
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

theorem Frame.start (E:Frame p A D s b (a+1) n z) (small:t+b<D)
    (v:Tint p (a+2) t z f) (M:Moves p (a+2) f) (J:First p (a+1) f):
    Vote p (a+2) f (Needs p (a+1) t b z f):=by
  have K:=(index_le p (show 0<a+2 by omega)).trans (E.good.index_le (by omega))
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  obtain ⟨U,V,N,P,Q⟩:=E.dual small v M J
  exact ⟨⟨_,P⟩,fun _ e=>e.1,fun _ h=>(N ((h _ P).trans (h _ Q).symm)).elim⟩

theorem Frame.induce (odd:2<p) (D5:D≤5) (E:Frame p A D s b (a+t+1) n z)
    (small:t+b<D) (v:Tint p (a+t+2) t z f) (M:Moves p (a+t+2) f):
    Vote p (a+t+2) f (Needs p (a+t+1) t b z f):=by
  induction t generalizing n b z f with
  | zero=>
    have H:DecidedBy p (a+2) 1 1 z:=fun _ _ _ _ dx=>E.good.lip dx
    exact E.start small v M (v.first H)
  | succ t ih=>
    by_cases J:First p (a+t+2) f
    · exact E.start small v M J
    rw [frozen_iff] at J
    push Not at J
    have X:=(index_le p (show 0<a+t+3 by omega)).trans (E.good.index_le (by omega))
    obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le' (show 2≤n by omega)
    let T (i:F):=Needs p (a+t+1) t (b+1) (child z i) (f ∘ put i)
    have P:Poll p (a+t+2) f T:=by
      refine ⟨J,?_,?_⟩
      · intro i R
        exact ih (E.down i) (by omega) (v.down E.good.lip i) R
      intro i A M Z B Y j C H
      exact E.solo small D5 v M Z Y H
    exact P.combine odd v E.good (fun _ x=>x.1)
      (fun _ _ pay out=>Needs.up E.good v pay out)

theorem Frame.extend (odd:2<p) (D5:D≤5) (E:Frame p A D s 0 (a+t+1) n z)
    (small:t<D) (P:Prefix p (a+t+2) t z):Prefix p (a+t+2) (t+1) z:=by
  by_contra v
  obtain ⟨f,H⟩:=P.tint
  obtain ⟨_,_,N⟩:=(E.induce odd D5 small H (H.moves v)).any
  exact N (fun _ e=>by omega)

#print axioms Frame.extend

end Depth

end Torus.Pencil.Arbor
