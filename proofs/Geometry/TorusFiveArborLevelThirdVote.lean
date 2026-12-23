import TorusFiveArborLevelConsensus
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

variable {M₀ N₀:ℕ} {Z₀:ℕ→ℤ}

theorem Stage.third (three:p=3) (N:s≠0) (short:D≤a+5) (E:Stage p M₀ N₀ Z₀ A h D s b (a+t+1) n z)
    (bal:n=a+t+2+(B+1)) (enough:3≤t → ¬Dry p (a+t+1) B 3 z)
    (S:2≤t → ¬Scant p (a+t+1) B 3 z)
    (small:t+b<D) (v:Tint p (a+t+2) t z f) (M:Moves p (a+t+2) f):
    Vote p (a+t+2) f (Needs p (a+t+1) t b z f):=by
  have odd:2<p:=by omega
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
    obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le' (show 3≤n by omega)
    let T (i:F):=Needs p (a+t+1) t (b+1) (child z i) (f ∘ put i)
    have desc:∀ i:F,Moves p (a+t+2) (f ∘ put i) → Vote p (a+t+2) (f ∘ put i) (T i):=by
      intro i R
      apply ih (E.down i) (by omega) _ _ (by omega) (v.down E.good.lip i) R
      · intro ht w
        exact enough (by omega) (w.keep E.good ((tintPre v).lower (by omega)))
      intro ht w
      exact S (by omega) (w.keep E.good ((tintPre v).lower (by omega)))
    by_cases one:t=1
    · subst t
      obtain ⟨i,g⟩:=J
      exact E.combineTwo three N short small bal (S le_rfl) v g desc
    have P:Poll p (a+t+2) f T:=by
      refine ⟨J,desc,?_⟩
      intro i A M Z B Y j C H
      cases t with
      | zero=>
        have G:=v.down E.good.lip i
        have K:DecidedBy p (a+2) 1 1 (child z i):=fun _ _ _ _ dx=>Lip.sub E.good.lip i dx
        obtain ⟨x,y,ne,P,Q⟩:=(E.down i).dual (t:=0) (by omega) G M (G.first K)
        exact (ne ((Z _ P).trans (Z _ Q).symm)).elim
      | succ t=>
        apply budgetAgree odd _ (by omega) (show 3≤t.succ+1 by omega)
          (enough (by omega)) v Y H
        convert E.good using 1
        omega
    exact P.combine odd v E.good (fun _ x=>x.1)
      (fun _ _ pay out=>Needs.up E.good v pay out)

theorem Stage.thirdMore (three:p=3) (N:s≠0) (short:D≤a+5) (E:Stage p M₀ N₀ Z₀ A h D s 0 (a+t+1) n z)
    (room:D≤a+t+1) (tight:n≤2*(a+t+2)+3) (small:t<D) (P:Prefix p (a+t+2) t z):Prefix p (a+t+2) (t+1) z:=by
  have odd:2<p:=by omega
  by_contra v
  obtain ⟨f,H⟩:=P.tint
  obtain ⟨B,hB⟩:=Nat.exists_eq_add_of_le (E.good.high_odd odd)
  have bal:n=a+t+2+(B+1):=by omega
  have enough (_:3≤t):¬Dry p (a+t+1) B 3 z:=by
    intro w
    have :=w.bound E.good bal.le
    omega
  have S (ht:2≤t):¬Scant p (a+t+1) B 3 z:=by
    intro w
    have Low:=(odd_index (show 1<a+t+2 by omega) odd).trans (E.good.index_le (by omega))
    have R:=E.good
    rw [bal] at R
    exact w.bound R (by omega) (by omega) (by omega) N E.low
  obtain ⟨_,_,N⟩:=(E.third three N short bal enough S small H (H.moves v)).any
  exact N (fun _ e=>by omega)

#print axioms Stage.thirdMore

end Depth

end Torus.Pencil.Arbor
