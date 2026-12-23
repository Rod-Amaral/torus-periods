import TorusFiveArborLevelCoverage
import TorusFiveArborLevelBlank
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

variable {M₀ N₀:ℕ} {Z₀:ℕ→ℤ}

theorem Stage.solidBlock (E:Stage p M₀ N₀ Z₀ A h D s b (a+1) (n+1) z)
    (small:t+b<D) (P:Solo (Needs p (a+1) t b z f) U) (ne:V≠U)
    (td:t<d) (db:d≤t+b) (N:r≠0) (C:Solid p (a+1) (f ∘ put i) V)
    (B:Blank p a d (child z i) (f ∘ put i) V r):False:=by
  have K:∀j<b,RoomAt p (a+1) (t+1+j) z f V:=by
    by_contra G
    have X:=Nat.pow_pos (prime p).pos (n:=a+1)
    exact ne (P V ⟨⟨put i 0,put_lt i X,C 0 X⟩,G⟩)
  have L:Prefix p (a+1) d (child z i):=
    fun x hx y hy=>B.same x hx y hy (C _ hx) (C _ hy)
  apply (E.down i).reject (k:=t+b-d) (by omega) (by omega) L N
    (fun x hx=>B.clear x hx (C x hx))
  intro j hj
  rw [show d+1+j=t+1+(d-t+j) by omega]
  exact ((K _ (by omega)).down E.good.lip i).fill C

theorem Stage.merge (odd:2<p) (E:Stage p M₀ N₀ Z₀ A h D s b (a+1) (n+1) z)
    (small:t+1+b<D) (v:Tint p (a+2) (t+1) z f)
    (M:∃i:F,Moves p (a+1) (f ∘ put i))
    (sub:∀i:F,Moves p (a+1) (f ∘ put i) →
      Council p a t (b+1) (child z i) (f ∘ put i)):
    Council p (a+1) (t+1) b z f:=by
  let T (i:F):=Needs p a t (b+1) (child z i) (f ∘ put i)
  have P:Poll p (a+1) f T:=by
    refine ⟨M,fun i h=>(sub i h).vote,?_⟩
    intro i U m w V Y j W C
    exact (sub i m).agrees E.good v w Y C
  have lift:∀i B,T i B → Beyond p (a+1) f i B → Needs p (a+1) (t+1) b z f B:=
    fun _ _ u w=>Needs.up E.good v u w
  have R:=P.combine odd v E.good (fun _ x=>x.1) lift
  refine ⟨R,?_⟩
  intro U single V Y d td db r N B
  obtain ⟨W,ne,Z⟩:=R.only U single
  have h:V≠U:=fun e=>ne ((Z.unique Y).trans e)
  obtain ⟨all,alt⟩:=coverage P v E.good lift single Y
  rcases alt with ⟨i,C⟩|⟨i,m,Q,A⟩
  · exact E.solidBlock small single h td db N C (B.down E.good.lip all i)
  exact (sub i m).guard U Q V A d (by omega) (by omega) r N (B.down E.good.lip all i)

#print axioms Stage.solidBlock
#print axioms Stage.merge

end Depth

end Torus.Pencil.Arbor
