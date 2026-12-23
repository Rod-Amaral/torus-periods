import TorusFiveChainGridMask
namespace Torus.Chain
open Torus.Sixteen Torus.Weave Finset

open scoped Classical
noncomputable section

abbrev I23 := Fin 23

theorem halve64 {α : Type} (f : α → Point) (h : Cap 16 64 f)
    (all : ∀ i j, ((f i).2:F) = ((f j).2:F)) : Cap 16 32 (fun i => shrink (f i)) := by
  intro i j k ij ik jk line
  apply h i j k ij ik jk
  obtain ⟨a,b,t,u,ax,ay,bx,by'⟩ := line
  have move {v : α} {c : ℤ} (he : (f v).2/2 - (f i).2/2 ≡ c*u [ZMOD (32:ℕ)]) :
      (f v).2-(f i).2 ≡ c*(2*u) [ZMOD (64:ℕ)] := by
    have eq : (f v).2-(f i).2 = 2*((f v).2/2-(f i).2/2) := by
      have d := Int.emod_add_mul_ediv (f v).2 2
      have e : (f v).2 ≡ (f i).2 [ZMOD (2:ℕ)] := (ZMod.intCast_eq_intCast_iff _ _ 2).mp (all v i)
      rw [show (f v).2%2 = (f i).2%2 from e] at d
      linear_combination Int.emod_add_mul_ediv (f i).2 2 - d
    rw [eq,mul_left_comm]
    exact he.mul_left' (c:=2)
  exact ⟨a,b,t,2*u,ax,move ay,bx,move by'⟩



structure Rays64 where
  z:I23→V
  clean:∀i j k:I23,i≠j→i≠k→j≠k→Disjoint (rays (z j-z i)) (rays (z k-z i))

theorem rays64_of_cap (f:I23→Point) (h:Cap 16 64 f) : ∃A:Rays64,A.z=(fun i=>xy 16 (f i)):=by
  let z (i:I23):=xy 16 (f i)
  refine ⟨⟨z,?_⟩,rfl⟩
  intro i j k ij ik jk
  apply Finset.disjoint_left.mpr
  intro d dj dk
  obtain ⟨s,rfl⟩:=ZMod.intCast_surjective d
  have mv (v:I23) (e:(s:H) ∈ rays (z v-z i)) :
      (f v).1-(f i).1 ≡ ((f v).2-(f i).2)*s [ZMOD (16:ℕ)] := by
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_sub,Int.cast_mul,Int.cast_sub,mul_comm]
    exact (mem_filter.mp e).2
  exact h i j k ij ik jk
    ⟨(f j).2-(f i).2,(f k).2-(f i).2,s,1,mv j dj,by simp,mv k dk,by simp⟩

variable (A:Rays64) {i j k:I23} {d:U}

theorem Rays64.budget (i:I23) (L:Finset H) :
    ∑j ∈ univ.erase i,(rays (A.z j-A.z i) ∩ L).card ≤ L.card:=by
  have pd:((univ.erase i:Finset I23):Set I23).PairwiseDisjoint
      (fun j=>rays (A.z j-A.z i) ∩ L):=by
    intro j hj k hk ne
    exact (A.clean i j k (mem_erase.mp hj).1.symm (mem_erase.mp hk).1.symm ne).mono
      inter_subset_left inter_subset_left
  rw [←card_biUnion pd]
  exact card_le_card (biUnion_subset.mpr fun _ _=>inter_subset_right)

theorem Rays64.total (i:I23) : ∑j ∈ univ.erase i,(rays (A.z j-A.z i)).card ≤ 16:=by
  have E:=A.budget i univ
  simp only [inter_univ,show (univ:Finset H).card=16 by decide] at E
  exact E


structure Board where
  pt : I23→Point
  ok : Cap 16 64 pt

variable (B:Board)
abbrev Board.x (i:I23):ℤ:=(B.pt i).1
abbrev Board.y (i:I23):ℤ:=(B.pt i).2
def Board.band (c:ℤ):=univ.filter (fun i=>B.y i%2=c)
def Board.zone (c r:ℤ):=(B.band c).filter (fun i=>B.x i%2=r)
def Board.part (r d:ℤ):=(B.zone 0 r).filter (fun i=>B.y i%4=d)
abbrev Board.key (i:I23):=at64 (B.pt i)
abbrev Board.vec (i:I23):V:=xy 16 (B.pt i)
def Board.cost (i j:I23) := (rays (B.vec j-B.vec i)).card

theorem Board.bound (i:I23) : ∑j ∈ univ.erase i,B.cost i j ≤ 16:=by
  obtain ⟨A,h⟩:=rays64_of_cap B.pt B.ok
  have E:=A.total i
  rw [h] at E
  exact E

theorem Board.sum : (B.band 0).card+(B.band 1).card=23:=by
  have g : ∀i,B.y i%2≠0↔B.y i%2=1:=by intro i;omega
  simpa only [band,g,card_univ,Fintype.card_fin,I23] using
    (card_filter_add_card_filter_not (s:=univ) (fun i=>B.y i%2=0))

theorem Board.bisect (c:ℤ) :
    (B.zone c 0).card+(B.zone c 1).card=(B.band c).card:=by
  have g : ∀i,B.x i%2≠0↔B.x i%2=1:=by intro i;omega
  simpa only [zone,g] using (card_filter_add_card_filter_not (s:=B.band c) (fun i=>B.x i%2=0))

theorem Board.band_mem (c:ℤ) (i:I23) : i∈B.band c ↔ B.y i%2=c:=by simp [band]
theorem Board.zone_mem (c r:ℤ) (i:I23) :
    i∈B.zone c r ↔ B.y i%2=c ∧ B.x i%2=r:=by simp [zone,band]
theorem Board.part_mem (r d:ℤ) (i:I23) :
    i∈B.part r d ↔ (B.y i%2=0 ∧ B.x i%2=r) ∧ B.y i%4=d:=by simp [part,zone,band]

theorem Board.split (r:ℤ) :
    (B.part r 0).card+(B.part r 2).card=(B.zone 0 r).card:=by
  have E:=card_filter_add_card_filter_not (s:=B.zone 0 r) (fun i=>B.y i%4=0)
  rw [←E]
  unfold part
  congr 2
  ext i
  simp only [mem_filter,B.zone_mem]
  omega

end

end Torus.Chain
