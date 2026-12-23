import TorusFiveStackPanel
namespace Torus.Strips
open Finset
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p


variable (h : Grid q p f) (big:43≤q) (lt:q<p)
include h big lt

theorem Grid.universal (i:I) : Common p f (low q (f i)) :=
  h.common i (fun g => (h.wall big lt).2 (h.swap.wide lt g))

theorem Grid.read {i j : I} (e:low p (f i)=low p (f j)) :
    col q (f i)=col q (f j) ∧ low q (f i)=low q (f j) := by
  obtain ⟨k,x,u,r⟩:=h.at_common (h.universal big lt i) (col q (f i)) (col p (f j))
  have a:=u.symm.trans (h.swap.fixed r ((h.fixed x u).trans e))
  refine ⟨?_,a⟩
  by_contra ne
  exact (h.wall big lt).1 ⟨i,j,h.universal big lt i,ne,a,e⟩

theorem Grid.frozen {i j : I} (e:low p (f i)=low p (f j)) :
    high q (f i)=high q (f j) := by
  obtain ⟨x,u⟩:=h.read big lt e
  choose k a b c using h.at_common (h.universal big lt i)
  let tag (v) := low p (f (k v 0))
  have same (v r) : low p (f (k v r))=tag v :=
    h.fixed ((a v r).trans (a v 0).symm) ((b v r).trans (b v 0).symm)
  let S : Panel q p f:=⟨low q (f i),low p (f i),tag,k,a,b,c,same⟩
  let v := col q (f i)
  have size : 2<S.out.card := by
    have sub : (univ.erase v) ⊆ S.out := by
      intro w hw
      refine mem_filter.mpr ⟨mem_univ _,fun bad => (mem_erase.mp hw).1 ?_⟩
      exact (a w 0).symm.trans (h.read big lt (i:=k w 0) (j:=i) bad).1
    have := card_le_card sub
    rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card] at this
    omega
  have fz (r:P) : high q (f (k v r))=high q (f (k v 0)) :=
    S.freeze h lt.ne size (i:=v) (h.fixed (a v 0) (b v 0)) r
  have ei : k v (col p (f i))=i := h.single (a v _) (b v _) (c v _)
  have ej : k v (col p (f j))=j := h.single ((a v _).trans x) ((b v _).trans u) (c v _)
  have g := (fz (col p (f i))).trans (fz (col p (f j))).symm
  rwa [ei,ej] at g

theorem Grid.copy (i : I) (r : P) :
    ∃ k, col q (f k)=col q (f i) ∧ low p (f k)=low p (f i) ∧ col p (f k)=r := by
  obtain ⟨k,x,u,j⟩:=h.at_common (h.universal big lt i) (col q (f i)) r
  exact ⟨k,x,h.fixed x u,j⟩

#print axioms Grid.frozen
#print axioms Grid.copy
end Torus.Strips
