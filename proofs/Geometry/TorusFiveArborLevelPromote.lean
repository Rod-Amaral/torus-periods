import TorusFiveArborLevelTwoColors
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

variable {M₀ N₀:ℕ} {Z₀:ℕ→ℤ}

theorem Stage.promote (E:Stage p M₀ N₀ Z₀ A h D s b (a+1) n z)
    (three:p=3) (N:s≠0) (short:D≤a+3) (small:2+b<D)
    (bal:n=a+2+(B+1)) (enough:¬Scant p (a+1) B 3 z)
    (v:Tint p (a+2) 2 z f) (M:Majority p (a+1) (f ∘ put i) V)
    (C:Solid p (a+1) (f ∘ put j) W) (ne:V≠W)
    (both:∀x<p^(a+2),f x=W ∨ f x=V):Majority p (a+2) f V:=by
  subst n
  have K:=E.charge (t:=2) (by omega) N short small enough v M C ne
    (g:=fun x=>f x=V) (fun x hx neq=>(both x hx).resolve_left neq)
  change 3*p^(a+1)≤2*groupSize p (a+2) f V at K
  unfold Majority
  have E:p^(a+2)=3*p^(a+1):=by
    rw [show a+2=a+1+1 by omega,pow_succ']
    exact congrArg (· * p^(a+1)) three
  have o:Odd (p^(a+2)):=by
    have Q:Odd p:=by rw [three];decide
    exact Q.pow
  obtain ⟨w,W⟩:=o
  omega

def LocalVotes (p a b:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (f:ℕ→ZMod p):Prop:=
  ∀i:ZMod p,Moves p (a+1) (f ∘ put i) →
    Vote p (a+1) (f ∘ put i) (Needs p a 1 (b+1) (child z i) (f ∘ put i))

theorem Stage.oneWinner (E:Stage p M₀ N₀ Z₀ A h D s b (a+3) (n+3) z)
    (three:p=3) (N:s≠0) (short:D≤a+2+3) (small:2+b<D)
    (bal:n+3=a+4+(B+1)) (enough:¬Scant p (a+3) B 3 z)
    (v:Tint p (a+4) 2 z f) (J:Moves p (a+3) (f ∘ put i))
    (vote:LocalVotes p (a+2) b z f):∃U,Needs p (a+3) 2 b z f U:=by
  have odd:2<p:=by omega
  obtain ⟨U,u⟩:=(vote i J).any
  by_cases out:Beyond p (a+3) f i U
  · exact ⟨_,Needs.up E.good v u out⟩
  have T:Majority p (a+4) f U:=Beyond.blocked odd out
  by_contra! h
  have solo:Solo (Needs p (a+2) 1 (b+1) (child z i) (f ∘ put i)) U:=by
    intro V w
    exact Beyond.unique (fun m=>h V (Needs.up E.good v w m)) out
  obtain ⟨V,ne,M⟩:=(vote i J).only U solo
  have W:=(E.down i).onlyTwo odd (by omega) (v.down E.good.lip i) J solo M
  unfold Beyond at out
  push Not at out
  apply ne
  refine (E.promote three N short small bal enough v M
    (show Solid p (a+3) (f ∘ put (i+1)) U from out _ (by simp)) ne ?_).unique T
  intro x hx
  obtain ⟨l,y,hy,rfl⟩:=breakdown hx
  by_cases g:l=i
  · subst l;exact W y hy
  exact Or.inl (out l g y hy)

#print axioms Stage.oneWinner

end Depth

end Torus.Pencil.Arbor
