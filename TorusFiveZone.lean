import TorusFiveSolvedRows

/-! Any realized row profile satisfies the necessary projected multiplicity rules. -/
namespace Torus.Five.Profile
open Torus.Pencil Balanced Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {d : ℕ} {a b t : ℤ} {s z : K}

noncomputable def points (T : Data) (d : ℕ) (a b t : ℤ) (s z : K) : Plane := by
  classical
  exact fun i => univ.filter (fun v => ∃ X Y : ℤ,
    Occurs T d a b t (rep i+5*X) (rep z+rep s*rep i+5*Y) ∧ v = (Y:K)-s*X)

theorem arcs (ht : Valid T) (small : d ≤ 3) (bn : (b:K) ≠ 0) (sn : s ≠ 0) (a t : ℤ) (z : K) :
    Arc (points T d a b t s z) := by
  intro i j k ji ki x hx y hy w hw e
  by_contra jk
  classical
  unfold points at hx hy hw
  obtain ⟨_,p,u,P,rfl⟩ := mem_filter.mp hx
  obtain ⟨_,q,v,Q,rfl⟩ := mem_filter.mp hy
  obtain ⟨_,r,m,M,rfl⟩ := mem_filter.mp hw
  have g := projected ht small bn (s:=rep s) (by rwa [cast_rep])
    (i:=rep i) (j:=rep j) (k:=rep k) (by simpa using ji.symm)
    (by simpa using ki.symm) (by simpa using jk) P Q M
  simp only [cast_rep] at g
  apply g
  rw [div_eq_div_iff (sub_ne_zero.mpr ji) (sub_ne_zero.mpr ki)] at e
  linear_combination e

theorem member {i : K} {X Y : ℤ} (o : Occurs T d a b t (rep i+5*X) Y)
    (val : (Y:K) = s*i+z) :
    ((((Y-rep z-rep s*rep i)/5:ℤ):K)-s*X) ∈ points T d a b t s z i := by
  have h := five_dvd (Y-rep z-rep s*rep i) (by
    simp only [Int.cast_sub,Int.cast_mul,cast_rep,val]
    ring)
  classical
  unfold points
  refine mem_filter.mpr ⟨mem_univ _,X,(Y-rep z-rep s*rep i)/5,?_,rfl⟩
  rw [Int.mul_ediv_cancel' h,show rep z+rep s*rep i+(Y-rep z-rep s*rep i) = Y by ring]
  exact o

theorem minor {m n : K → ℕ} (h : Rules n) (le : ∀ i, m i ≤ n i) : Rules m where
  bound i := (le i).trans (h.bound i)
  three i j k a b c x y z := (Nat.add_le_add (Nat.add_le_add (le i) (le j)) (le k)).trans
    (h.three _ _ _ a b c (x.trans_le (le i)) (y.trans_le (le j)) (z.trans_le (le k)))
  four i j k l a b c d e f x := (Nat.add_le_add (Nat.add_le_add (le j) (le k)) (le l)).trans
    (h.four _ _ _ _ a b c d e f (x.trans_le (le i)))
  two i j k l a b c d e f x y z := (le l).trans (h.two _ _ _ _ a b c d e f
    (x.trans_le (le i)) (y.trans_le (le j)) (z.trans_le (le k)))
  midpoint i j v u w a b c d e f g r l k x y t q :=
    h.midpoint i j v u w a b c d e f g r l k (x.trans_le (le i)) (y.trans_le (le j))
      (t.trans (le u)) (q.trans (le v))
  single i j k v u a b c d e f g r l p x y z w := (le u).trans
    (h.single _ _ _ _ _ a b c d e f g r l p (x.trans_le (le i)) (y.trans_le (le j))
      (z.trans_le (le k)) (w.trans_le (le v)))

#print axioms arcs
end Torus.Five.Profile
