import TorusFiveEightDirs

namespace Torus.Eight
open Finset
abbrev I := Fin 10

structure Board where
  z : I → V
  clean : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
     Disjoint (slots (z j-z i)) (slots (z k-z i))

theorem from_cap (f : I → Point) (h : Cap 8 8 f) : Nonempty Board := by
  let z (i : I) := xy 8 (f i)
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
        (f v).2-(f i).2 ≡ ((f v).1-(f i).1)*s [ZMOD (8:ℕ)] := by
      rw [← ZMod.intCast_eq_intCast_iff,Int.cast_sub,Int.cast_mul,Int.cast_sub,mul_comm]
      change (z v).2 - (z i).2 = (s:H)*((z v).1-(z i).1)
      simpa only [val,dir,Prod.snd_sub,Prod.fst_sub,one_mul,sub_eq_zero] using e
    exact ⟨(f j).1-(f i).1,(f k).1-(f i).1,1,s,by simp,mv j E,by simp,mv k F⟩
  obtain ⟨s,hs⟩ := ZMod.intCast_surjective (2*(u.val:H))
  have mv (v : I) (e : val (.inr u) (z v-z i)=0) :
      (f v).1-(f i).1 ≡ ((f v).2-(f i).2)*s [ZMOD (8:ℕ)] := by
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_sub,Int.cast_mul,Int.cast_sub,hs,mul_comm]
    change (z v).1 - (z i).1 = 2*(u.val:H)*((z v).2-(z i).2)
    symm
    simpa only [val,dir,Prod.snd_sub,Prod.fst_sub,one_mul,sub_eq_zero] using e
  exact ⟨(f j).2-(f i).2,(f k).2-(f i).2,s,1,mv j E,by simp,mv k F,by simp⟩

variable (B : Board)
abbrev Board.d (i j : I) := B.z j-B.z i
def Board.row (i : I) (t : V) := univ.filter (fun j => low (B.d i j)=t)

theorem Board.mem (i j : I) (t : V) : j ∈ B.row i t ↔ low (B.d i j)=t := by
  simp [Board.row]

theorem Board.same (i j : I) (e : low (B.d i j)=0) (t : V) :
    B.row i t=B.row j t := by
  rw [Board.d,low_sub,sub_eq_zero] at e
  ext k
  simp only [Board.mem,Board.d,low_sub,e]

theorem Board.total (i : I) : ∑ t ∈ colors, (B.row i t).card = 10 :=
  (card_eq_sum_card_fiberwise (s:=univ) (t:=colors)
    (f:=fun j => low (B.d i j)) (fun _ _ => low_mem _)).symm.trans (by simp [I])

theorem Board.budget (i : I) (S : Finset I) (hi : i ∉ S) (L : Finset D) :
    ∑ j ∈ S, (slots (B.d i j) ∩ L).card ≤ L.card := by
  have pd : (S : Set I).PairwiseDisjoint (fun j => slots (B.d i j) ∩ L) := by
    intro j hj k hk ne
    exact (B.clean i j k (fun e => hi (e.symm ▸ hj)) (fun e => hi (e.symm ▸ hk)) ne).mono
      inter_subset_left inter_subset_left
  rw [← card_biUnion pd]
  exact card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right)

theorem Board.size (i : I) :
    (B.row i 0).card + 2 * ((univ.erase i).filter (fun j => mid (B.d i j)=0)).card ≤ 4 := by
  let S := (univ : Finset I).erase i
  have bound := B.budget i S (notMem_erase i _) univ
  simp only [inter_univ,card_univ,card_dirs] at bound
  have lo (j : I) :
      1 + (if low (B.d i j)=0 then 1 else 0) +
      2 * (if mid (B.d i j)=0 then 1 else 0) ≤ (slots (B.d i j)).card := by
    simpa only [mul_ite,mul_one,mul_zero] using Torus.Eight.size (B.d i j)
  have w := (sum_le_sum (s:=S) (fun j _ => lo j)).trans bound
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← card_filter,← card_filter,sum_const,
    smul_eq_mul,mul_one] at w
  have sz : S.card=9 := by simp [S,I]
  have hi : i ∈ B.row i 0 := (B.mem _ _ _).mpr (by rw [Board.d,sub_self];rfl)
  have e : S.filter (fun j => low (B.d i j)=0) = (B.row i 0).erase i := by
    ext x; simp [S,Board.row,and_comm]
  rw [e,card_erase_of_mem hi,sz] at w
  unfold S at w
  omega

theorem Board.loss (i j : I) (ij : i ≠ j) (same : low (B.d i j)=0)
    (t : V) (ne : t ≠ 0) :
    (slots (B.d i j) ∩ block t).card + (B.row i t).card ≤ 4 := by
  have jn : j ∉ B.row i t := fun h => ne (((B.mem _ _ _).mp h).symm.trans same)
  have ni : i ∉ insert j (B.row i t) := by
    rw [mem_insert,B.mem,Board.d,sub_self,show low 0=0 by rfl]
    exact not_or.mpr ⟨ij,Ne.symm ne⟩
  have w := (B.budget _ _ ni (block t)).trans (blocks t)
  rw [sum_insert jn] at w
  refine le_trans (Nat.add_le_add_left ?_ _) w
  rw [show (B.row i t).card = ∑ _ ∈ B.row i t, (1:ℕ) by simp]
  exact sum_le_sum fun k hk => by
    have e := (B.mem _ _ _).mp hk
    have d := primitive (B.d i k) (e.trans_ne ne)
    rwa [e] at d

#print axioms Board.size
#print axioms Board.loss
end Torus.Eight
