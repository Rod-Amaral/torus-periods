import TorusFiveTwinGridSquare
namespace Torus.Weave
open Torus.Sixteen Finset

abbrev J:=Fin 19
def rays (z:V):Finset H:=univ.filter fun t=>z.1=t*z.2
def lane (d:U):Finset H:=univ.filter fun t=>times 8 (t,1)=ink d
def stretch (z:V):V:=(z.1,2*z.2)

set_option maxHeartbeats 8000000
theorem double : ∀z:V, 2*score z X ≤ (rays (stretch z)).card:=by decide +kernel
theorem subscore : ∀d:U,d.2=1→∀z:V,score z d ≤ (rays z ∩ lane d).card:=by decide +kernel
theorem lanes : ∀d:U,(lane d).card≤8:=by decide +kernel
theorem hit : ∀z:V,(digit 1 z).2=1→1≤(rays z).card:=by decide +kernel

structure Field where
  z:J→V
  clean:∀i j k:J,i≠j→i≠k→j≠k→Disjoint (rays (z j-z i)) (rays (z k-z i))

theorem rays_of_cap (f:J→Point) (h:Cap 16 32 f) : ∃A:Field,A.z=(fun i=>xy 16 (f i)):=by
  let z (i:J):=xy 16 (f i)
  refine ⟨⟨z,?_⟩,rfl⟩
  intro i j k ij ik jk
  apply Finset.disjoint_left.mpr
  intro d dj dk
  obtain ⟨s,rfl⟩:=ZMod.intCast_surjective d
  have mv (v:J) (e:(s:H) ∈ rays (z v-z i)) :
      (f v).1-(f i).1 ≡ ((f v).2-(f i).2)*s [ZMOD (16:ℕ)] := by
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_sub,Int.cast_mul,Int.cast_sub,mul_comm]
    exact (mem_filter.mp e).2
  exact h i j k ij ik jk
    ⟨(f j).2-(f i).2,(f k).2-(f i).2,s,1,mv j dj,by simp,mv k dk,by simp⟩

variable (A:Field) {i j k:J} {d:U}

theorem Field.budget (i:J) (L:Finset H) :
    ∑j ∈ univ.erase i,(rays (A.z j-A.z i) ∩ L).card ≤ L.card:=by
  have pd:((univ.erase i:Finset J):Set J).PairwiseDisjoint
      (fun j=>rays (A.z j-A.z i) ∩ L):=by
    intro j hj k hk ne
    exact (A.clean i j k (mem_erase.mp hj).1.symm (mem_erase.mp hk).1.symm ne).mono
      inter_subset_left inter_subset_left
  rw [←card_biUnion pd]
  exact card_le_card (biUnion_subset.mpr fun _ _=>inter_subset_right)

theorem Field.total (i:J) : ∑j ∈ univ.erase i,(rays (A.z j-A.z i)).card ≤ 16:=by
  have E:=A.budget i univ
  simp only [inter_univ,show (univ:Finset H).card=16 by decide] at E
  exact E

theorem Field.injective (h:∀i:J,∃k:J,(digit 1 (A.z k-A.z i)).2=1) :
    Function.Injective A.z:=by
  intro i j e
  by_contra n
  obtain ⟨k,g⟩:=h i
  have ik:i≠k:=by rintro rfl;rw [sub_self] at g;exact (by decide:(digit 1 0).2≠1) g
  have jk:j≠k:=by rintro rfl;rw [e,sub_self] at g;exact (by decide:(digit 1 0).2≠1) g
  obtain ⟨t,ht⟩:=card_pos.mp (hit _ g)
  apply disjoint_left.mp (A.clean i j k n ik jk) _ ht
  simp [e,rays]

theorem Field.exterior (hd:d.2=1) (ij:i≠j) (h:Lead 8 (A.z k-A.z i) d)
    (nd:d≠0) (s:Lead 8 (A.z j-A.z i) 0) : Sixteen.det (A.z j-A.z i) (A.z k-A.z i) ≠ 0:=by
  have ik : i≠k:=fun e=> h.ne nd (sub_eq_zero.mpr (congrArg A.z e.symm))
  have jk : j≠k:=by rintro rfl;exact nd (h.unique s)
  have a:∀x:V,∀d:U,d.2=1→times 8 x=ink d→∃c:H,c*x.2=1:=by decide +kernel
  obtain ⟨c,hc⟩:=a _ d hd h
  intro z
  let x:=A.z j-A.z i
  let y:=A.z k-A.z i
  refine disjoint_left.mp (A.clean i j k ij ik jk)
    (show y.1*c ∈ rays x from mem_filter.mpr ⟨mem_univ _,?_⟩) (mem_filter.mpr ⟨mem_univ _,?_⟩)
  · change c*y.2=1 at hc
    change x.1*y.2-x.2*y.1=0 at z
    calc
      x.1=x.1*(c*y.2):=by rw [hc,mul_one]
      _=y.1*c*x.2:=by linear_combination c*z
  rw [mul_assoc,hc,mul_one]

#print axioms Field.exterior

end Torus.Weave
