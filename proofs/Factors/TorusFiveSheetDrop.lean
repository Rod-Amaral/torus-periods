import TorusFiveMinimum
namespace Torus.Sheets
open Finset Pencil
variable {p a b n : ℕ} [Fact p.Prime] {f : Fin (2*p^a) → Point}

def xcoord (n : ℕ) (u : Point) : ZMod n := u.1
def digit (p : ℕ) (u : Point) : ZMod p := u.2

theorem drop (h : Cap (p^a) (p^(b+1)) f)
    (same : ∀ i j, digit p (f i)=digit p (f j)) :
    tau (p^a) (p^b) = 2*p^a := by
  let i₀ : Fin (2*p^a) := ⟨0,Nat.mul_pos (by decide) (Nat.pow_pos (Tree.prime p).pos)⟩
  have div (i) : (p:ℤ) ∣ (f i).2-(f i₀).2 :=
    Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ p).mp (same i₀ i))
  choose z hz using div
  have dz (i j) : (f j).2-(f i).2 = p*(z j-z i) := by
    rw [mul_sub,←hz,←hz,sub_sub_sub_cancel_right]
  refine le_antisymm (tau_bound _ _) (le_tau (Nat.pow_pos (Tree.prime p).pos) ?_)
  refine ⟨fun i => ((f i).1,z i),?_⟩
  intro i j k ij ik jk
  rintro ⟨r,s,l,t,x,y,u,v⟩
  change z j-z i ≡ r*t [ZMOD (p^b:ℕ)] at y
  change z k-z i ≡ s*t [ZMOD (p^b:ℕ)] at v
  apply h i j k ij ik jk
  refine ⟨r,s,l,p*t,x,?_,u,?_⟩
  · rw [dz,pow_succ',Nat.cast_mul,mul_left_comm r]
    exact y.mul_left'
  rw [dz,pow_succ',Nat.cast_mul,mul_left_comm s]
  exact v.mul_left'

theorem varies (ha : 0<a) (h : Cap (p^a) (p^heightIndex p a) f) :
    ∃ i j, digit p (f i)≠digit p (f j) := by
  by_contra! fixed
  have hi := index_le p ha
  obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero (show heightIndex p a≠0 by omega)
  rw [e] at h
  have le : heightIndex p a ≤ k := (power_full_iff (Tree.prime p) ha).mp (drop h fixed)
  omega

#print axioms varies
end Torus.Sheets
