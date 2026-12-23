import TorusFiveTwinGridFit
namespace Torus.Weave
open Torus.Sixteen Finset

open scoped Classical
variable {m:ℕ} {a b:H} {x y z:V} {d e f g u v w:U} {i j k l:Fin m}

structure Square (m:ℕ) where
  z : Fin m → V
  clean : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
     Disjoint (slots (z j-z i)) (slots (z k-z i))

theorem square_of_cap (f : Fin m → Point) (h : Cap 16 16 f) : ∃B:Square m,B.z=(fun i=>xy 16 (f i)) := by
  let z (i : Fin m) := xy 16 (f i)
  refine ⟨⟨z,?_⟩,rfl⟩
  intro i j k ij ik jk
  apply Finset.disjoint_left.mpr
  intro d dj dk
  have E := (mem_filter.mp dj).2
  have F := (mem_filter.mp dk).2
  apply h i j k ij ik jk
  rcases d with t|u
  · obtain ⟨s,rfl⟩ := ZMod.intCast_surjective t
    have mv (v : Fin m) (e : val (.inl (s:H)) (z v-z i)=0) :
        (f v).2-(f i).2 ≡ ((f v).1-(f i).1)*s [ZMOD (16:ℕ)] := by
      rw [← ZMod.intCast_eq_intCast_iff,Int.cast_sub,Int.cast_mul,Int.cast_sub,mul_comm]
      change (z v).2 - (z i).2 = (s:H)*((z v).1-(z i).1)
      simpa only [Sixteen.val,Sixteen.det,dir,Prod.snd_sub,Prod.fst_sub,one_mul,sub_eq_zero] using e
    exact ⟨(f j).1-(f i).1,(f k).1-(f i).1,1,s,by simp,mv j E,by simp,mv k F⟩
  obtain ⟨s,hs⟩ := ZMod.intCast_surjective (2*(u.val:H))
  have mv (v : Fin m) (e : val (.inr u) (z v-z i)=0) :
      (f v).1-(f i).1 ≡ ((f v).2-(f i).2)*s [ZMOD (16:ℕ)] := by
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_sub,Int.cast_mul,Int.cast_sub,hs,mul_comm]
    change (z v).1 - (z i).1 = 2*(u.val:H)*((z v).2-(z i).2)
    symm
    simpa only [Sixteen.val,Sixteen.det,dir,Prod.snd_sub,Prod.fst_sub,one_mul,sub_eq_zero] using e
  exact ⟨(f j).2-(f i).2,(f k).2-(f i).2,s,1,mv j E,by simp,mv k F,by simp⟩

variable (B : Square m)
abbrev Square.vec (i j : Fin m) := B.z j-B.z i

theorem Square.budget (i : Fin m) (S : Finset (Fin m)) (hi : i ∉ S) (L : Finset D) :
    ∑ j ∈ S, (slots (B.vec i j) ∩ L).card ≤ L.card := by
  have pd : (S : Set (Fin m)).PairwiseDisjoint (fun j => slots (B.vec i j) ∩ L) := by
    intro j hj k hk ne
    exact (B.clean i j k (fun e => hi (e.symm ▸ hj)) (fun e => hi (e.symm ▸ hk)) ne).mono
      inter_subset_left inter_subset_left
  rw [← card_biUnion pd]
  exact card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right)


theorem Square.injective (h:5≤m) : Function.Injective B.z:=by
  intro i j eq
  by_contra ne
  obtain ⟨k,ik,jk⟩:∃k:Fin m,i≠k ∧ j≠k:=
    by
      let S:Finset (Fin m):={i,j}
      have a:S.card≤2:=by
        unfold S
        exact (card_insert_le _ _).trans (by simp)
      have b:0<((univ:Finset (Fin m))\S).card:=by
        rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin];omega
      obtain ⟨k,hk⟩:=card_pos.mp b
      simp only [mem_sdiff,mem_univ,true_and,S,mem_insert,mem_singleton,not_or] at hk
      exact ⟨k,Ne.symm hk.1,Ne.symm hk.2⟩
  obtain ⟨d,h⟩:=enough (B.z k-B.z i)
  apply disjoint_left.mp (B.clean i j k ne ik jk) _ h
  simp [eq,slots,Sixteen.val,Sixteen.det]

theorem Square.exterior (ij:i≠j) (h:Lead 8 (B.vec i k) d) (hd:d≠0)
    (s:Lead 8 (B.vec i j) 0) : Sixteen.det (B.vec i j) (B.vec i k) ≠ 0:=by
  have ik : i≠k:=fun e=> h.ne hd (sub_eq_zero.mpr (congrArg B.z e.symm))
  have jk : j≠k:=by rintro rfl;exact hd (h.unique s)
  obtain ⟨t,c,eq⟩:=primitive (B.vec i k) (h.symm ▸ ink_ne hd : times 8 (B.vec i k)≠0)
  intro z
  refine disjoint_left.mp (B.clean i j k ij ik jk) (show t ∈ slots (B.vec i j) from ?_) ?_
  · apply mem_filter.mpr;refine ⟨mem_univ _,?_⟩
    rw [Sixteen.val,eq,det_left,det_flip,z,neg_zero,mul_zero]
  · apply mem_filter.mpr;refine ⟨mem_univ _,?_⟩
    rw [Sixteen.val,eq,det_left,det_self,mul_zero]


theorem Square.to_short (small:m≤14) (big:5≤m)
    (alloc:∀i:Fin m, ∑j ∈ univ.erase i, score (B.vec i j) X ≤ lim m) :
    ∃A:Plate m,Short A ∧ A.z=B.z:=by
  let bound (d:U) := if d=X then lim m else 8
  have E:∀i:Fin m,∀d:U,d≠0→True→
      ∑j ∈ univ.erase i, score (B.z j-B.z i) d ≤ bound d:=by
    intro i d _ _
    unfold bound
    split
    · subst d;exact alloc i
    exact (B.budget i _ (notMem_erase i _) (block d)).trans (blocks d)
  let A:Plate m:=⟨B.z,fun _=>True,bound,B.injective big,E,fun _ ij h hd s=>B.exterior ij h hd s⟩
  refine ⟨A,⟨small,fun _=>trivial,?_,?_⟩,rfl⟩
  · change bound X=lim m;simp [bound]
  intro d _ ne
  exact ite_eq_right ne

#print axioms Square.to_short

end Torus.Weave
