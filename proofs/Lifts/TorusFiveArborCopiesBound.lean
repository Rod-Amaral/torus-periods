import TorusFiveArborCopiesDown
namespace Torus.Projection.Box.Copies
open Finset Torus.Shear Rigid Torus.Pencil Torus.Tree
open scoped Classical
variable {ι κ:Type} {p q a b k m n r s t d:ℕ} [Fact p.Prime]
variable {f:ι→Point} {g:κ→Finset ι} {S T:Finset κ} {V W:Finset ι} {i j l:κ}

theorem Family.labels (ha:0<a) (H:Family (p^a) n f g S) (K:2<S.card):
    ∃c:κ→ℕ,∀i∈S,c i<p ∧ ∀x∈g i,label f p x=c i:=by
  have E (i:κ):∃c:ℕ,i∈S → c<p ∧ ∀x∈g i,label f p x=c:=by
    by_cases I:i∈S
    · obtain ⟨y,Y⟩:=card_pos.mp (show 0<(g i).card by rw [H.size i I];exact Nat.pow_pos (prime p).pos)
      exact ⟨label f p y,fun _=>⟨ZMod.val_lt _,fun x X=>H.constant ha K I X Y⟩⟩
    exact ⟨0,fun Y=>False.elim (I Y)⟩
  choose c E using E
  exact ⟨c,E⟩

theorem Family.bound (ha:0<a) (H:Family (p^a) (p^b) f g S):
    S.card≤p^(b+1-heightIndex p a):=by
  have P:=prime p
  have M:=index_le p ha
  induction b generalizing f S with
  | zero=>
    have Z:S.card≤1:=by
      by_contra! R
      have:=H.base ha R
      omega
    exact Z.trans (Nat.one_le_pow _ _ P.pos)
  | succ b ih=>
    by_cases Y:1<S.card
    · have R:=H.base ha Y
      have E:b+1+1-heightIndex p a=(b+1-heightIndex p a)+1:=by omega
      rw [E,pow_succ']
      by_cases W:2<S.card
      · obtain ⟨c,T⟩:=H.labels ha W
        rw [card_eq_sum_card_fiberwise (s:=S) (t:=range p) (f:=c)
          (fun i I=>mem_range.mpr (T i I).1)]
        calc
          _ ≤ ∑ _∈range p,p^(b+1-heightIndex p a):=by
            apply sum_le_sum
            intro u _
            apply ih
            apply H.down (filter_subset _ _) (c:=u)
            intro i I x X
            obtain ⟨J,U⟩:=mem_filter.mp I
            exact ((T i J).2 _ X).trans U
          _ = _:=by simp
      exact (le_of_not_gt W).trans (P.two_le.trans
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos P.pos)))
    exact (le_of_not_gt Y).trans (Nat.one_le_pow _ _ P.pos)

#print axioms Family.bound

end Torus.Projection.Box.Copies
