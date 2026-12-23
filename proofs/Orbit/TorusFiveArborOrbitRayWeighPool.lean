import TorusFiveArborOrbitRayWeighPair
namespace Torus.Duplex.Ridge.Weighted
open Digits Ovals Finset TwoRows
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section
variable {a b d n t q:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (q^b)} {c f:ZMod q} {r:ZMod (2^a)}
variable [Fact q.Prime]

variable {g h:Pick t q}


def pool (F:Board q a (b+1) t) (x:ZMod 2) (P:ZMod (q^b)):Finset (ZMod (2^a)):=
  univ.filter (fun r=>∃i u,F.S (i,x,u)=r ∧
    ((u=0 ∧ i∈live F x P) ∨ ∀j v,F.S (j,x,v)=r → j∈live F x P))

theorem pool_zero (I:i∈live F x P):F.S (i,x,0)∈pool F x P:=
  mem_filter.mpr ⟨mem_univ _,i,0,rfl,.inl ⟨rfl,I⟩⟩

theorem pool_all (F:Board q a (b+1) t) (x:ZMod 2) (P:ZMod (q^b))
    (i:Fin t) (u:ZMod q) (H:∀j v,F.S (j,x,v)=F.S (i,x,u) → j∈live F x P):
    F.S (i,x,u)∈pool F x P:=
  mem_filter.mpr ⟨mem_univ _,i,u,rfl,.inr H⟩

theorem one_prefix {Q:ZMod (q^b)} (I:i∈live F x P) (J:i∈live F x Q):P=Q:=
  ((mem_filter.mp I).2.symm.trans (mem_filter.mp J).2)

theorem pool_tally (F:Board q a (b+1) t) (xy:x≠y):
    ∑P,(pool F x P).card≤2^a:=by
  have E:(↑(univ:Finset (ZMod (q^b))):Set (ZMod (q^b))).PairwiseDisjoint (pool F x):=by
    intro P _ Q _ ne
    apply disjoint_left.mpr
    intro r U V
    obtain ⟨i,u,A,M⟩:=(mem_filter.mp U).2
    obtain ⟨j,v,B,N⟩:=(mem_filter.mp V).2
    rcases M with ⟨rfl,I⟩|M <;> rcases N with ⟨rfl,J⟩|N
    · have W:i=j:=F.bin_inj xy 0 (A.trans B.symm)
      exact ne (one_prefix (W ▸ I) J)
    · exact ne (one_prefix I (N i 0 A))
    · exact ne (one_prefix (M j 0 B) J)
    exact ne (one_prefix (M i u A) (N i u A))
  have L:=card_le_univ (univ.biUnion (pool F x))
  rwa [card_biUnion E,ZMod.card] at L

theorem base (xy:x≠y):(live F x P).card≤(pool F x P).card:=by
  rw [←card_image_of_injective (live F x P) (F.bin_inj xy 0)]
  apply card_le_card
  intro r R
  obtain ⟨i,I,rfl⟩:=mem_image.mp R
  exact pool_zero I

end
end Torus.Duplex.Ridge.Weighted
