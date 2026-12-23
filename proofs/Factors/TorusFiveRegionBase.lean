import TorusFivePairedObstruction

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p k l : ℕ} [Fact p.Prime] {B : Board a p} {z : ZMod p}
    {F G : ZMod p → Idx a p} {b c : ℤ}

structure Cluster (B : Board a p) (z : ZMod p) (b : ℤ) (F : ZMod p → Idx a p) (l : ℕ) :
    Prop extends Column B z b F where
  le : l≤a+1
  all : ∀ c, Agree l b c → ∃ G, Column B z c G ∧ ∀ r,B.high (F r)=B.high (G r)

structure MaximalCluster (B : Board a p) (z : ZMod p) (b : ℤ) (F : ZMod p → Idx a p) (l : ℕ) :
    Prop extends Cluster B z b F l where
  minimal : ∀ m, Cluster B z b F m → l≤m

theorem Column.maximal (f : Column B z b F) : ∃ l, MaximalCluster B z b F l := by
  have ex : ∃ m, Cluster B z b F m := by
    refine ⟨a+1,f,le_rfl,?_⟩
    intro c bc
    exact ⟨F,⟨f.toTrack,fun r => (f.loc r).trans bc⟩,fun _ => rfl⟩
  exact ⟨Nat.find ex,Nat.find_spec ex,fun _ h => Nat.find_min' ex h⟩

theorem Cluster.equal (d : Cluster B z b F l) (odd : 2<p) (bc : Agree l b c)
    (g : Column B z c G) (r) : B.high (F r)=B.high (G r) := by
  obtain ⟨E,e,q⟩ := d.all c bc
  rw [←e.unique g odd (by rfl)]
  exact q r

theorem MaximalCluster.no_split (d : MaximalCluster B z b F l) (odd : 2<p) (lt : k<l)
    {u : ℤ} {S T} (fork : Fork B z b k u S T) : False := by
  apply lt.not_ge
  apply d.minimal
  refine ⟨d.toColumn,lt.le.trans d.le,?_⟩
  intro c bc
  obtain ⟨G,g⟩ := fork.present odd bc
  exact ⟨G,g,fork.rigid odd (by rfl) bc d.toColumn g⟩

noncomputable def Board.band (B : Board a p) (z : ZMod p) (b : ℤ) (l : ℕ) (R : Finset (ZMod p)) :=
  univ.filter fun i => B.Y i=z ∧ Agree l b (B.x i) ∧ B.X i∈R

variable {R : Finset (ZMod p)} {i j : Idx a p}

theorem Board.in_band (B : Board a p) :
    i∈B.band z b l R ↔ B.Y i=z ∧ Agree l b (B.x i) ∧ B.X i∈R := by simp [Board.band]

theorem Cluster.info (d : Cluster B z b F l) (odd : 2<p) (hi : i∈B.band z b l R) :
    B.Y i=z ∧ Agree l b (B.x i) ∧ B.X i∈R ∧ B.high i=B.high (F (B.X i)) := by
  obtain ⟨yi,bi,ri⟩ := B.in_band.mp hi
  obtain ⟨G,g,e⟩ := B.column odd i
  rw [yi] at g
  exact ⟨yi,bi,ri,by rw [d.equal odd bi g,e]⟩

noncomputable def binSet (a l : ℕ) (b : ℤ) :=
  univ.filter (fun x : ZMod (W a) => Agree l b x.val)

theorem mem_bin (le : l≤a+1) (x : ℤ) :
    (x : ZMod (W a)) ∈ binSet a l b ↔ Agree l b x := by
  have q : Agree (a+1) (↑(x : ZMod (W a)).val) x := by
    have e := (ZMod.intCast_eq_intCast_iff (↑(x : ZMod (W a)).val) x (W a)).mp (by simp)
    simpa only [Agree,W,Nat.cast_pow,Nat.cast_ofNat] using e
  rw [binSet,mem_filter,and_iff_right (mem_univ _)]
  exact ⟨fun e => e.trans (down q le),fun e => e.trans (down q le).symm⟩

#print axioms MaximalCluster.no_split
end Torus.Paired
