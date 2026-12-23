import TorusFiveArborOrbitRayAtlas

namespace Torus.Near
open ArcGap Finset Tall Average TangentProof
open scoped Classical
variable {p q a b k d m n r s j l : ℕ} [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "M" => ZMod m
local notation "Q" => ZMod (q^a)
variable {S:Finset (XY p)}
variable {V U:Finset I}

variable [NeZero m]
variable {A:ZMod m→Finset (XY p)} {x y:ZMod m}

def tag (A:ZMod m→Finset (XY p)) (S:Finset (XY p)):Finset (ZMod m):=
  univ.filter fun c=>A c=S

omit [Fact p.Prime] in
theorem scarce (A:ZMod m→Finset (XY p)):
    ∃x:ZMod m,(univ.image A).card*(tag A (A x)).card≤m:=by
  let H:=univ.image A
  obtain ⟨S,h,E⟩:=exists_min_image H (fun S=>(tag A S).card)
    ⟨A 0,mem_image.mpr ⟨0,mem_univ _,rfl⟩⟩
  obtain ⟨x,_,rfl⟩:=mem_image.mp h
  have B:(↑H:Set (Finset (XY p))).PairwiseDisjoint (tag A):=by
    intro S _ T _ ne
    apply disjoint_left.mpr
    intro c b u
    exact ne ((mem_filter.mp b).2.symm.trans (mem_filter.mp u).2)
  have L:=card_le_univ (H.biUnion (tag A))
  rw [card_biUnion B,ZMod.card] at L
  have R:=sum_le_sum E
  rw [sum_const,smul_eq_mul] at R
  exact ⟨x,R.trans L⟩

def disputes (A:ZMod m→Finset (XY p)) (x:ZMod m):Finset (XY p):=
  ((univ.image A).erase (A x)).biUnion fun T=>A x∩T

omit [Fact p.Prime] in
theorem mem_disputes {u:XY p}:
    u∈disputes A x ↔ u∈A x ∧ ∃y:ZMod m,A y≠A x ∧ u∈A y:=by
  constructor
  · intro h
    obtain ⟨T,L,R⟩:=mem_biUnion.mp h
    obtain ⟨N,G⟩:=mem_erase.mp L
    obtain ⟨y,_,rfl⟩:=mem_image.mp G
    exact ⟨(mem_inter.mp R).1,y,N,(mem_inter.mp R).2⟩
  rintro ⟨u₁,y,N,u₂⟩
  exact mem_biUnion.mpr ⟨A y,mem_erase.mpr ⟨N,mem_image.mpr ⟨y,mem_univ _,rfl⟩⟩,
    mem_inter.mpr ⟨u₁,u₂⟩⟩

omit [Fintype I] in
theorem Atlas.disputes_bound (T:Atlas m p d f A) (D:129*d+257≤p) (x:M):
    (disputes A x).card≤(univ.image A).card*4:=by
  unfold disputes
  apply card_biUnion_le.trans
  have L:=sum_le_card_nsmul ((univ.image A).erase (A x)) (fun s=>(A x∩s).card) 4 (by
    intro S h
    obtain ⟨N,g⟩:=mem_erase.mp h
    obtain ⟨y,_,rfl⟩:=mem_image.mp g
    exact T.four D N.symm)
  rw [smul_eq_mul] at L
  exact L.trans (Nat.mul_le_mul_right _ (card_le_card (erase_subset ..)))

end Torus.Near
