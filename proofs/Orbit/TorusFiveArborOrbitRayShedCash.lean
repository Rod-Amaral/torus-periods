import TorusFiveArborOrbitRayShedLeaf
namespace Torus.Duplex.Ridge.Peel
open Weighted
open Digits Ovals Finset TwoRows
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section
variable {a b d n t q:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (q^b)} {c f:ZMod q} {r:ZMod (2^a)}
variable [Fact q.Prime]

variable {k m:ℕ} {h:ℤ} {U:Finset (Fin t)}


def cash (F:Board q a (b+1) t) (x:ZMod 2) (T:Finset (Fin t)):Finset (ZMod (2^a)):=
  univ.filter (fun r=>∃i u,F.S (i,x,u)=r ∧
    ((u=0 ∧ i∈T) ∨ ∀j v,F.S (j,x,v)=r → j∈T))

def piece (F:Board q a (b+1) t) (x:ZMod 2) (T:Finset (Fin t)) (k:ℕ) (z:ZMod q):=
  T.filter (fun i=>dig q (q^k) (F.h (i,x,0))=z)

theorem cash_base (xy:x≠y):T.card≤(cash F x T).card:=by
  rw [←card_image_of_injective T (F.bin_inj xy 0)]
  apply card_le_card
  intro r R
  obtain ⟨i,I,rfl⟩:=mem_image.mp R
  exact mem_filter.mpr ⟨mem_univ _,i,0,rfl,.inl ⟨rfl,I⟩⟩

theorem cash_mono (F:Board q a (b+1) t) (x:ZMod 2) (A:T⊆U):
    cash F x T⊆cash F x U:=by
  intro r R
  obtain ⟨i,u,H,G⟩:=(mem_filter.mp R).2
  refine mem_filter.mpr ⟨mem_univ _,i,u,H,?_⟩
  rcases G with ⟨rfl,K⟩|G
  · exact .inl ⟨rfl,A K⟩
  exact .inr (fun j v J=>A (G j v J))

theorem piece_cost (F:Board q a (b+1) t) (xy:x≠y) (T:Finset (Fin t)) (k:ℕ):
    ∑z,(cash F x (piece F x T k z)).card≤(cash F x T).card:=by
  let f:=fun z=>cash F x (piece F x T k z)
  have E:(↑(univ:Finset (ZMod q)):Set (ZMod q)).PairwiseDisjoint f:=by
    intro z _ w _ ne
    have X {i:Fin t} (I:i∈piece F x T k z) (J:i∈piece F x T k w):False:=
      ne ((mem_filter.mp I).2.symm.trans (mem_filter.mp J).2)
    apply disjoint_left.mpr
    intro r U V
    obtain ⟨i,u,A,M⟩:=(mem_filter.mp U).2
    obtain ⟨j,v,B,N⟩:=(mem_filter.mp V).2
    rcases M with ⟨rfl,I⟩|M <;> rcases N with ⟨rfl,J⟩|N
    · have W:i=j:=F.bin_inj xy 0 (A.trans B.symm)
      exact X (W ▸ I) J
    · exact X I (N i 0 A)
    · exact X (M j 0 B) J
    exact X (M i u A) (N i u A)
  change ∑z,(f z).card≤_
  rw [←card_biUnion E]
  apply card_le_card
  intro r R
  obtain ⟨z,_,I⟩:=mem_biUnion.mp R
  exact cash_mono F x (show piece F x T k z⊆T from filter_subset _ _) I

theorem piece_total (F:Board q a (b+1) t) (x:ZMod 2) (T:Finset (Fin t)) (k:ℕ):
    ∑z,(piece F x T k z).card=T.card:=by
  simpa [piece] using sum_card_fiberwise_eq_card_filter T univ
    (fun i=>dig q (q^k) (F.h (i,x,0)))

end
end Torus.Duplex.Ridge.Peel
