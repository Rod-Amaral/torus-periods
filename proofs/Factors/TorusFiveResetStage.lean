import TorusFiveRegionChain

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p k l : ℕ} [Fact p.Prime] {B : Board a p} {z : ZMod p}
    {F G : ZMod p → Idx a p} {b c : ℤ}

variable {u : ℤ} {R S : Finset (ZMod p)} {i j : Idx a p}

def Stage (B : Board a p) (z : ZMod p) (k : ℕ) :=
  ∀ m,0<m → m≤k → ∀ u,Beam a m u → ∀ D, short a D → Represents a m u D →
    ∀ i,B.Y i=z → B.dense z (B.f i) D

theorem Stage.solo (stage : Stage B z k) (odd : 2<p) (f : Column B z b F)
    {m : ℕ} (pos : 0<m) (le : m≤k) : Alone B z F m univ := by
  intro r _ i xi yi u beam eq
  obtain ⟨D,s,rep⟩ := beam.exists
  have full := stage m pos le u beam D s rep _ (f.y r)
  exact inject (B.paired odd _ s) full.1 ((rep.on _ _ _).mpr (by rfl))
    ((rep.on _ _ _).mpr eq) ((f.x r).trans xi.symm) ((f.y r).trans yi.symm)

theorem Stage.aligned (stage : Stage B z k) (odd : 2<p) (hi : k≤a)
    (f : Column B z b F) (l : ℕ) : Aligned B z b F l (k+1) univ := by
  suffices all : ∀ m≤k, Aligned B z b F l (m+1) univ from all _ le_rfl
  intro m le
  induction m with
  | zero => exact f.aligned odd l _
  | succ m ih =>
    exact (ih (by omega)).advance (by rfl) (stage.solo odd f (by omega) le)
      (by omega) (by omega)

theorem Stage.lip (stage : Stage B z k) (odd : 2<p) (hi : k≤a)
    (f : Column B z b F) (yi : B.Y i=z) (le : l≤a+1)
    (close : Agree l b (B.x i)) : Agree (l+(k+1)) (B.y (F (B.X i))) (B.y i) := by
  by_cases same : Agree (a+1) (B.x (F (B.X i))) (B.x i)
  · rw [f.same_x odd yi same]
  obtain ⟨m,hm,x,n⟩ := first_diff same
  have ge : l≤m := by
    by_contra! h
    exact n (down ((down (f.loc _) le).trans close) h)
  have ix : i∈B.band z b l univ := B.in_band.mpr ⟨yi,close,mem_univ _⟩
  exact down (stage.aligned odd hi f l i ix m hm x n) (Nat.add_le_add_right ge _)

theorem Stage.sweep (stage : Stage B z k) (odd : 2<p) (hi : k≤a) (yi : B.Y i=z) (d : ℕ) :
    ∃ G, Track B z G ∧ ∀ r, Agree (a+1+k) (2^k*B.x i-2^d*B.y i)
      (2^k*B.x (G r)-2^d*B.y (G r)) := by
  rcases le_or_gt k d with le|lt
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
    obtain ⟨G,g,on,_⟩ := B.track odd (2^j) i
    rw [yi] at g
    refine ⟨G,g,?_⟩
    intro r
    have e := (B.col_eq _ _ _).mp ((B.vertical _ _ _).mp (on r)).symm
    rw [pow_add (2:ℤ) k j,mul_assoc ((2:ℤ)^k) _ _,mul_assoc ((2:ℤ)^k) _ _,←mul_sub,←mul_sub]
    exact scale k e
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le lt.le
  have pos : 0<m := by omega
  have beam : Beam a m 1 := ⟨pos,by omega,Or.inl (by decide)⟩
  obtain ⟨D,s,rep⟩ := beam.exists
  have full := stage m pos (by omega) 1 beam D s rep _ yi
  obtain ⟨G,g,on,_⟩ := B.dense_track odd s full
  refine ⟨G,g,?_⟩
  intro r
  have e := (rep.on _ _ _).mp (on r)
  obtain ⟨t,ht⟩ := Int.modEq_iff_dvd.mp e
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-t,?_⟩
  unfold stripe at ht
  unfold Board.x Board.y
  rw [hm,show a+1+(d+m)=d+(a+1+m) by omega,pow_add (2:ℤ) d m,pow_add (2:ℤ) d (a+1+m)]
  linear_combination -(2:ℤ)^d * ht

#print axioms Stage.sweep
end Torus.Paired
