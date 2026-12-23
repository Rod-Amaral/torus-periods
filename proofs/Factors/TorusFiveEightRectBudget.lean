import TorusFiveEightRectDirs

namespace Torus.Rectangle8
open Finset

structure Board where
  f : I → Point
  cap : Cap 8 16 f

theorem double_cast (x : ℤ) : 2*(((x:H).val):J)=2*(x:J) := by
  have e : (↑(x:H).val:ℤ) ≡ x [ZMOD (8:ℕ)] := by
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_natCast,ZMod.natCast_zmod_val]
  have v := e.mul_left' (c:=2)
  change 2*↑(x:H).val ≡ 2*x [ZMOD (16:ℕ)] at v
  rw [← ZMod.intCast_eq_intCast_iff,Int.cast_mul,Int.cast_mul,Int.cast_ofNat,
    Int.cast_natCast] at v
  exact v

variable (B : Board)
abbrev Board.x (i : I) : H := (B.f i).1
abbrev Board.y (i : I) : J := (B.f i).2
abbrev Board.p (i : I) : P := py (B.y i)
abbrev Board.q (i : I) : P := px (B.x i)
abbrev Board.d (i j : I) : V := (B.x j-B.x i,B.y j-B.y i)

theorem Board.cleanL {i j k : I} (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    Disjoint (long (B.d i j)) (long (B.d i k)) := by
  apply disjoint_left.mpr
  intro t hj hk
  obtain ⟨u,rfl⟩ := ZMod.intCast_surjective t
  have mv (v : I) (h : (u:H) ∈ long (B.d i v)) :
      (B.f v).1-(B.f i).1 ≡ ((B.f v).2-(B.f i).2)*u [ZMOD (8:ℕ)] := by
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_sub,Int.cast_mul,Int.cast_sub,mul_comm]
    simpa only [Board.d,Board.x,Board.y,map_sub,map_intCast] using (mem_filter.mp h).2
  exact B.cap i j k ij ik jk ⟨(B.f j).2-(B.f i).2,(B.f k).2-(B.f i).2,u,1,
    mv j hj,by simp,mv k hk,by simp⟩

theorem Board.cleanS {i j k : I} (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    Disjoint (short (B.d i j)) (short (B.d i k)) := by
  apply disjoint_left.mpr
  intro t hj hk
  have mv (v : I) (h : t ∈ short (B.d i v)) :
      (B.f v).2-(B.f i).2 ≡ ((B.f v).1-(B.f i).1)*(2*(t.val:ℤ)) [ZMOD (16:ℕ)] := by
    have e := (mem_filter.mp h).2
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_ofNat,
      Int.cast_natCast,mul_comm,mul_right_comm,← double_cast,Int.cast_sub]
    simpa only [Board.d,Board.x,Board.y,mul_right_comm] using e
  exact B.cap i j k ij ik jk ⟨(B.f j).1-(B.f i).1,(B.f k).1-(B.f i).1,1,2*(t.val:ℤ),
    by simp,mv j hj,by simp,mv k hk⟩

theorem Board.budget (f : V → Finset H) (cl : ∀ {i j k : I}, i≠j → i≠k → j≠k →
    Disjoint (f (B.d i j)) (f (B.d i k))) (i : I) (S : Finset I) (hi : i ∉ S) :
    ∑ j ∈ S, (f (B.d i j)).card ≤ 8 := by
  have pd : (S : Set I).PairwiseDisjoint (fun j => f (B.d i j)) := by
    intro j hj k hk ne
    exact cl (fun e => hi (e.symm ▸ hj)) (fun e => hi (e.symm ▸ hk)) ne
  rw [← card_biUnion pd]
  exact (card_le_univ _).trans_eq eight

def Board.row (p : P) := univ.filter (fun i => B.p i=p)
def Board.out (p : P) := univ.filter (fun i => B.p i≠p)
@[simp] theorem Board.inR (i : I) (p : P) : i ∈ B.row p ↔ B.p i=p := by simp [Board.row]
@[simp] theorem Board.inO (i : I) (p : P) : i ∈ B.out p ↔ B.p i≠p := by simp [Board.out]

theorem Board.split (p : P) : (B.row p).card + (B.out p).card = 12 := by
  rw [Board.row,Board.out,card_filter_add_card_filter_not]
  simp [I]

theorem Board.far (i : I) :
    (B.out (B.p i)).card ≤ ∑ j ∈ B.out (B.p i), (long (B.d i j)).card := by
  rw [show (B.out (B.p i)).card = ∑ _ ∈ B.out (B.p i), (1:ℕ) by simp]
  exact sum_le_sum fun j hj => across _ (by
    rw [Board.d,map_sub,sub_ne_zero];exact (B.inO j _).mp hj)

theorem Board.room (i : I) : (B.out (B.p i)).card ≤ 8 :=
  (B.far i).trans (B.budget long B.cleanL _ _ (by simp))

theorem Board.one {i j : I} (ij : i ≠ j) (p : B.p j=B.p i) :
    (long (B.d i j)).card + (B.out (B.p i)).card ≤ 8 := by
  have w := B.budget long B.cleanL i (insert j (B.out (B.p i))) (by simp [ij])
  rw [sum_insert (by simp [p])] at w
  exact (Nat.add_le_add_left (B.far i) _).trans w

theorem Board.two {i j k : I} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (p : B.p j=B.p i) (q : B.p k=B.p i) :
    (long (B.d i j)).card + ((long (B.d i k)).card + (B.out (B.p i)).card) ≤ 8 := by
  have w := B.budget long B.cleanL i (insert j (insert k (B.out (B.p i)))) (by simp [ij,ik])
  rw [sum_insert (by simp [p,jk]),sum_insert (by simp [q])] at w
  exact (Nat.add_le_add_left (Nat.add_le_add_left (B.far i) _) _).trans w

#print axioms Board.two
end Torus.Rectangle8
