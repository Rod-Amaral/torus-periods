import TorusFiveCrossWide
namespace Torus.Transversal
open Finset Strips Stack Chord Mirror.Spin
open scoped Classical
noncomputable section
variable {a b c d k r n p q:ℕ} [Fact p.Prime] [Fact q.Prime] {I:Type} [Fintype I] {f:I→Point} {i j u:I}

local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "C" => ZMod c

variable (h:Stage c k q p f)
include h


theorem Stage.private_labels (ne:col c (f i)≠col c (f u)) (l:low q (f i)=low q (f u)) :
    ∃S:Finset P, q≤S.card+c^k/p ∧
      (∀v∈S,∃j:I,low p (f j)=v) ∧
      ∀j:I,low p (f j)∈S→col c (f j)=col c (f i) := by
  let _:NeZero (c^k):=⟨pow_ne_zero _ h.small.ne_zero⟩
  choose G D E F T using h.move i
  let tag (x:Q):P:=low p (f (G x 0))
  have pin (x:Q) (s:P) : low p (f (G x s))=tag x:=
    h.fixed ((D x s).trans (D x 0).symm) ((E x s).trans (E x 0).symm)
      ((F x s).trans (F x 0).symm)
  have imp (x y:Q) (s t:P) (m:low (c^k) (f (G x s))=low (c^k) (f (G y t))) : x=y:=by
    have d:=h.wide (i:=G y t) (u:=u) (fun a=>ne ((D y t).symm.trans a)) ((F y t).trans l)
      ((D x s).trans (D y t).symm) ((F x s).trans (F y t).symm) m
    exact (E x s).symm.trans (d.trans (E y t))
  let V:=univ.filter fun x:Q=>∀j:I,low p (f j)=tag x→col c (f j)=col c (f i)
  let W:Finset Q:=Vᶜ
  let key (v:Q×P):=low (c^k) (f (G v.1 v.2))
  have cost:W.card≤c^k/p:=by
    have inj:Set.InjOn key (↑(W ×ˢ (univ:Finset P))) := by
      rintro ⟨x,s⟩ hx ⟨y,t⟩ _ e
      have eq:=imp x y s t e
      subst y
      have bad:¬∀j:I,low p (f j)=tag x→col c (f j)=col c (f i):=by
        intro a
        exact (mem_compl.mp (mem_product.mp hx).1) (mem_filter.mpr ⟨mem_univ _,a⟩)
      push Not at bad
      obtain ⟨z,hz,nz⟩:=bad
      have v:=h.tall (i:=G x t) (u:=z) (fun g=>nz (g.symm.trans (D x t)))
        ((pin x t).trans hz.symm) ((D x s).trans (D x t).symm)
        ((pin x s).trans (pin x t).symm) e
      exact Prod.ext rfl ((T x s).symm.trans (v.trans (T x t)))
    have q:=card_le_univ ((W ×ˢ (univ:Finset P)).image key)
    rw [card_image_of_injOn inj,card_product,card_univ,ZMod.card,ZMod.card] at q
    exact (Nat.le_div_iff_mul_le (Tree.prime p).pos).mpr q
  have inj:Function.Injective tag:=by
    intro x y g
    have v:=h.read (i:=G x 0) (j:=G y 0) ((D y 0).trans (D x 0).symm) g
    exact (E x 0).symm.trans (v.1.trans (E y 0))
  refine ⟨V.image tag,?_,?_,?_⟩
  · rw [card_image_of_injective _ inj]
    have d:=card_add_card_compl V
    rw [ZMod.card] at d
    exact d.symm.le.trans (Nat.add_le_add_left cost _)
  · intro v hv
    obtain ⟨x,_,rfl⟩:=mem_image.mp hv
    exact ⟨G x 0,rfl⟩
  intro j hj
  obtain ⟨x,v,w⟩:=mem_image.mp hj
  exact (mem_filter.mp v).2 j w.symm

#print axioms Stage.private_labels

end
end Torus.Transversal
