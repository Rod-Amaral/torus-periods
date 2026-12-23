import TorusFiveArborLevelMerge
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

variable {M₀ N₀:ℕ} {Z₀:ℕ→ℤ}

theorem Stage.opening (E:Stage p M₀ N₀ Z₀ A h D s b (a+1) n z)
    (small:t+b<D) (v:Tint p (a+2) t z f) (M:Moves p (a+2) f)
    (J:First p (a+1) f):Council p (a+1) t b z f:=by
  refine ⟨E.start small v M J,?_⟩
  intro U L
  have K:=(index_le p (show 0<a+2 by omega)).trans (E.good.index_le (by omega))
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  obtain ⟨A,B,N,P,Q⟩:=E.dual small v M J
  exact (N ((L _ P).trans (L _ Q).symm)).elim

theorem Stage.council (odd:2<p) (E:Stage p M₀ N₀ Z₀ A h D s b (a+t+1) n z)
    (small:t+b<D) (v:Tint p (a+t+2) t z f) (M:Moves p (a+t+2) f):
    Council p (a+t+1) t b z f:=by
  induction t generalizing n b z f with
  | zero=>
    have H:DecidedBy p (a+2) 1 1 z:=fun _ _ _ _ dx=>E.good.lip dx
    exact E.opening small v M (v.first H)
  | succ t ih=>
    by_cases J:First p (a+t+2) f
    · exact E.opening small v M J
    rw [frozen_iff] at J
    push Not at J
    have X:=(index_le p (show 0<a+t+3 by omega)).trans (E.good.index_le (by omega))
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    exact E.merge odd small v J
      (fun i h=>ih (E.down i) (by omega) (v.down E.good.lip i) h)

theorem Stage.raisePrefix (odd:2<p) (E:Stage p M₀ N₀ Z₀ A h D s 0 (a+t+1) n z)
    (small:t<D) (P:Prefix p (a+t+2) t z):Prefix p (a+t+2) (t+1) z:=by
  by_contra v
  obtain ⟨f,H⟩:=P.tint
  obtain ⟨_,_,N⟩:=(E.council odd small H (H.moves v)).vote.any
  exact N (fun _ e=>by omega)

#print axioms Stage.council
#print axioms Stage.raisePrefix

end Depth

end Torus.Pencil.Arbor
