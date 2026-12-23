import TorusFiveFuseLedger
namespace Torus.Pencil.Fuse
open Finset

open Torus.Tree
variable {z:ℕ→ℤ} {p q:ℤ} {a b i j k l u v w r:K} {x y d h:ℕ}

def power (z:ℕ→ℤ) (x y d:ℕ) (r:K) := wt 4 d r ((y:ℤ)-x) (z y-z x)
def allFour (z:ℕ→ℤ) (x y:ℕ) := ∑ r:K,power z x y 4 r

theorem limit (G:FitsSlots 3 4 4 z) (hx:x<81) :
    ∑ y∈range 81,allFour z x y ≤81:=by
  unfold allFour
  rw [sum_comm]
  calc
    _ ≤∑ _:K,27:=sum_le_sum (fun r _=>G.bound x hx 4 le_rfl r (Or.inr rfl))
    _ = _ := by rw [sum_const,tri];rfl

theorem earns {X Y:ℤ} (lo:h<4) (hx:(y:ℤ)-x=3^h*X) (nz:(X:K)≠0)
    (hy:z y-z x=3^(h+d)*Y) (eq:(Y:K)=r*(X:K)) :
    3^h≤power z x y d r:=by
  have E:Exact 3 h ((y:ℤ)-x):=by
    simp only [Exact,hx,Nat.cast_ofNat,pow_succ]
    refine ⟨dvd_mul_right _ _,?_⟩
    intro w
    have V:=(mul_dvd_mul_iff_left (by positivity:(3:ℤ)^h≠0)).mp w
    exact nz ((ZMod.intCast_zmod_eq_zero_iff_dvd X 3).mpr V)
  have V:Y ≡ r.val*X [ZMOD (3:ℤ)] := by
    rw [show (3:ℤ)=↑(3:ℕ) from rfl,←ZMod.intCast_eq_intCast_iff]
    simpa using eq
  have M:matchAt 3 d h r ((y:ℤ)-x) (z y-z x):=by
    unfold matchAt
    rw [hx,hy,show h+1+d=h+d+1 by omega, pow_succ]
    simp only [Nat.cast_ofNat]
    rw [show (3:ℤ)^d*r.val*(3^h*X)=3^(h+d)*(r.val*X) by rw [pow_add];ring]
    exact V.mul_left'
  rw [power,wt_exact _ _ lo E,ite_eq_left M]

theorem unique_dir {X Y:ℤ} (lo:h<4) (hx:(y:ℤ)-x=3^h*X) (nz:(X:K)≠0)
    (hy:z y-z x=3^(h+d)*Y) :
    ∃r:K,3^h≤power z x y d r:=by
  exact ⟨(Y:K)/X,earns lo hx nz hy (div_mul_cancel₀ _ nz).symm⟩

theorem earns_all {X Y:ℤ} (lo:h<4) (hx:(y:ℤ)-x=3^h*X) (nz:(X:K)≠0)
    (hy:z y-z x=3^(h+4)*Y) :
    3^h≤allFour z x y:=by
  obtain ⟨r,g⟩:=unique_dir lo hx nz hy
  exact g.trans (single_le_sum (f:=fun r=>power z x y 4 r) (fun _ _=>Nat.zero_le _) (mem_univ r))

theorem exclude (G:FitsSlots 3 4 4 z) (hx:x<81) (hy:y<81)
    (busy:27≤power z x y d r) (hd:d≤4) (hr:r≠0 ∨ d=4)
    {t:ℕ} (ht:t<81) (ne:t≠y) : power z x t d r=0:=by
  have c:=G.bound x hx d hd r hr
  have l:({y,t}:Finset ℕ)⊆range 81:=by simp [insert_subset_iff,hy,ht]
  have V:=sum_le_sum_of_subset_of_nonneg (f:=fun u=>power z x u d r) l (fun _ _ _=>Nat.zero_le _)
  rw [sum_pair ne.symm] at V
  change ∑u∈range 81,power z x u d r≤27 at c
  omega

#print axioms exclude

end Torus.Pencil.Fuse
