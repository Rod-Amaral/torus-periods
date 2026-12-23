import TorusFiveSquareBits
namespace Torus.Sixteen
open Finset
open scoped Classical
variable {a b c r s t:H} {x y z w v:V} {d e f g:U} {i j k l:I}

abbrev D := H ⊕ Fin 8
def dir : D → V
  | .inl t => (1,t)
  | .inr u => (2*(u.val:H),1)
def val (d:D) (x:V) := det (dir d) x
def slots (x : V) : Finset D := univ.filter (fun d => val d x=0)
def block (t : U) : Finset D := univ.filter (fun d => times 8 (dir d) = ink t)

theorem blocks : ∀ t : U, (block t).card ≤ 8 := by decide +kernel
theorem enough (x:V) : (slots x).Nonempty :=
  (show ∀ x:V, ∃ d:D, val d x=0 by decide +kernel) x |>.imp fun _ h => mem_filter.mpr ⟨mem_univ _,h⟩

set_option maxHeartbeats 12000000 in
theorem primitive : ∀ x:V, times 8 x ≠ 0 → ∃ d:D, ∃ c:H, dir d=times c x :=
  by decide +kernel

structure Board where
  z : I → V
  clean : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
     Disjoint (slots (z j-z i)) (slots (z k-z i))

theorem from_cap (f : I → Point) (h : Cap 16 16 f) : Nonempty Board := by
  let z (i : I) := xy 16 (f i)
  refine ⟨z,?_⟩
  intro i j k ij ik jk
  apply Finset.disjoint_left.mpr
  intro d dj dk
  have E := (mem_filter.mp dj).2
  have F := (mem_filter.mp dk).2
  apply h i j k ij ik jk
  rcases d with t|u
  · obtain ⟨s,rfl⟩ := ZMod.intCast_surjective t
    have mv (v : I) (e : val (.inl (s:H)) (z v-z i)=0) :
        (f v).2-(f i).2 ≡ ((f v).1-(f i).1)*s [ZMOD (16:ℕ)] := by
      rw [← ZMod.intCast_eq_intCast_iff,Int.cast_sub,Int.cast_mul,Int.cast_sub,mul_comm]
      change (z v).2 - (z i).2 = (s:H)*((z v).1-(z i).1)
      simpa only [val,det,dir,Prod.snd_sub,Prod.fst_sub,one_mul,sub_eq_zero] using e
    exact ⟨(f j).1-(f i).1,(f k).1-(f i).1,1,s,by simp,mv j E,by simp,mv k F⟩
  obtain ⟨s,hs⟩ := ZMod.intCast_surjective (2*(u.val:H))
  have mv (v : I) (e : val (.inr u) (z v-z i)=0) :
      (f v).1-(f i).1 ≡ ((f v).2-(f i).2)*s [ZMOD (16:ℕ)] := by
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_sub,Int.cast_mul,Int.cast_sub,hs,mul_comm]
    change (z v).1 - (z i).1 = 2*(u.val:H)*((z v).2-(z i).2)
    symm
    simpa only [val,det,dir,Prod.snd_sub,Prod.fst_sub,one_mul,sub_eq_zero] using e
  exact ⟨(f j).2-(f i).2,(f k).2-(f i).2,s,1,mv j E,by simp,mv k F,by simp⟩

variable (B : Board)
abbrev Board.vec (i j : I) := B.z j-B.z i

theorem Board.budget (i : I) (S : Finset I) (hi : i ∉ S) (L : Finset D) :
    ∑ j ∈ S, (slots (B.vec i j) ∩ L).card ≤ L.card := by
  have pd : (S : Set I).PairwiseDisjoint (fun j => slots (B.vec i j) ∩ L) := by
    intro j hj k hk ne
    exact (B.clean i j k (fun e => hi (e.symm ▸ hj)) (fun e => hi (e.symm ▸ hk)) ne).mono
      inter_subset_left inter_subset_left
  rw [← card_biUnion pd]
  exact card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right)


theorem ink_ne (h:d≠0) : ink d≠0:= fun k=> h ((ink_eq d 0).mp k)

theorem Lead.ne (h:Lead a x d) (k:d≠0) : x≠0:=by
  intro e
  apply ink_ne k
  rw [← h,e];simp [times]

theorem Board.injective : Function.Injective B.z:=by
  intro i j eq
  by_contra ne
  obtain ⟨k,ik,jk⟩:∃k:I,i≠k ∧ j≠k:=
    (by decide +kernel:∀i j:I, ∃k:I, i≠k ∧ j≠k) i j
  obtain ⟨d,h⟩:=enough (B.z k-B.z i)
  apply disjoint_left.mp (B.clean i j k ne ik jk) _ h
  simp [eq,slots,val,det]

theorem Board.exterior (ij:i≠j) (h:Lead 8 (B.vec i k) d) (hd:d≠0)
    (s:Lead 8 (B.vec i j) 0) : det (B.vec i j) (B.vec i k) ≠ 0:=by
  have ik : i≠k:=fun e=> h.ne hd (sub_eq_zero.mpr (congrArg B.z e.symm))
  have jk : j≠k:=by rintro rfl;exact hd (h.unique s)
  obtain ⟨t,c,eq⟩:=primitive (B.vec i k) (h.symm ▸ ink_ne hd : times 8 (B.vec i k)≠0)
  intro z
  refine disjoint_left.mp (B.clean i j k ij ik jk) (show t ∈ slots (B.vec i j) from ?_) ?_
  · apply mem_filter.mpr;refine ⟨mem_univ _,?_⟩
    rw [val,eq,det_left,det_flip,z,neg_zero,mul_zero]
  · apply mem_filter.mpr;refine ⟨mem_univ _,?_⟩
    rw [val,eq,det_left,det_self,mul_zero]

#print axioms Board.exterior

end Torus.Sixteen
