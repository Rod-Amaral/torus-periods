import TorusFiveArborLevelPairSize
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

variable {M₀ N₀:ℕ} {Z₀:ℕ→ℤ}

theorem Stage.anySecond (E:Stage p M₀ N₀ Z₀ A h D s b (a+3) (n+3) z)
    (small:2+b<D)
    (v:Tint p (a+4) 2 z f) (J:Moves p (a+3) (f ∘ put i))
    (vote:LocalVotes p (a+2) b z f):∃U,Needs p (a+3) 2 b z f U:=by
  obtain ⟨U,u⟩:=(vote i J).any
  by_cases out:Beyond p (a+3) f i U
  · exact ⟨_,Needs.up E.good v u out⟩
  by_contra! h
  have solo:Solo (Needs p (a+2) 1 (b+1) (child z i) (f ∘ put i)) U:=by
    intro V w
    exact Beyond.unique (fun m=>h V (Needs.up E.good v w m)) out
  obtain ⟨V,ne,M⟩:=(vote i J).only U solo
  unfold Beyond at out
  push Not at out
  exact h U (E.solidPay small v M
    (show Solid p (a+3) (f ∘ put (i+1)) U from out _ (by simp)) ne)

theorem Stage.twoAll (E:Stage p M₀ N₀ Z₀ A h D s b (a+3) (n+3) z)
    (three:p=3) (small:2+b<D)
    (bal:n+3=a+4+(B+1)) (enough:Budget p (a+3) B 3 z)
    (v:Tint p (a+4) 2 z f) (J:Moves p (a+3) (f ∘ put i))
    (vote:LocalVotes p (a+2) b z f):
    Vote p (a+4) f (Needs p (a+3) 2 b z f):=by
  have odd:2<p:=by omega
  refine ⟨E.anySecond small v J vote,fun _ e=>e.1,?_⟩
  intro U alone
  by_cases all:∀u:F,Moves p (a+3) (f ∘ put u) →
      Solo (Needs p (a+2) 1 (b+1) (child z u) (f ∘ put u)) U
  case neg=>
    unfold Solo at all
    push Not at all
    obtain ⟨u,_,C,V,ne⟩:=all
    exact ⟨C,ne,Beyond.blocked odd (fun out=>ne (alone C (Needs.up E.good v V out)))⟩
  by_cases fixed:∃j W:F, Solid p (a+3) (f ∘ put j) W ∧ W≠U
  · obtain ⟨j,W,C,ne⟩:=fixed
    refine ⟨W,ne,all_majority (fun u=>?_)⟩
    by_cases M:Moves p (a+3) (f ∘ put u)
    · obtain ⟨B,_,Y⟩:=(vote u M).only U (all u M)
      have e:B=W:=by
        by_contra q
        exact ne (alone _ (E.solidPay small v Y C q))
      exact e ▸ Y
    have H:=fixedIf M
    have e:f (put u 0)=W:=by
      by_contra q
      exact ne (alone _ (E.solidPay small v H.many C q))
    rw [←e]
    exact H.many
  push Not at fixed
  have frozen (u:F) (m:¬Moves p (a+3) (f ∘ put u)):Solid p (a+3) (f ∘ put u) U:=by
    have H:=fixedIf m
    rwa [←fixed u _ H]
  have common (u:F):Present p (a+3) (f ∘ put u) U:=by
    by_cases M:Moves p (a+3) (f ∘ put u)
    · obtain ⟨B,X⟩:=(vote u M).any
      rw [←all u M _ X]
      exact X.1
    exact (frozen _ M).many.present
  obtain ⟨V,ne,Y⟩:=(vote i J).only U (all _ J)
  have maj (u:F) (M:Moves p (a+3) (f ∘ put u)):Majority p (a+3) (f ∘ put u) V:=by
    obtain ⟨W,NW,R⟩:=(vote u M).only U (all _ M)
    exact v.agree_heavy E.good common R Y NW ne ▸ R
  refine ⟨V,ne,?_⟩
  by_cases every:∀u:F,Moves p (a+3) (f ∘ put u)
  · exact all_majority (fun u=>maj u (every u))
  obtain ⟨j,m⟩:=not_forall.mp every
  have HH:Feasible p (a+4) (a+4+(B+1)) z:=by rw [←bal];exact E.good
  obtain ⟨l,li,x,hx,q⟩:=anotherMove three (by omega:2≤a+2) HH enough v Y (frozen j m) ne
  have move:Moves p (a+3) (f ∘ put l):=Classical.byContradiction fun g=>q (frozen _ g _ hx)
  have size (u:F) (g:Moves p (a+3) (f ∘ put u)):=
    (E.down u).manySecond odd (by omega) (v.down E.good.lip u) g (all _ g) (maj _ g)
  exact majorityFromPair three li (size _ J) (size _ move)

#print axioms Stage.anySecond
#print axioms Stage.twoAll

end Depth

end Torus.Pencil.Arbor
