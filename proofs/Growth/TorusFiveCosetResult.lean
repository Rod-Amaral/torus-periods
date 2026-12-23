import TorusFiveCosetSeparate
namespace Torus.Paired.Braid
open Finset Tall Shear Torus.Dyadic
open scoped Classical
variable {a p n:ℕ} [Fact p.Prime] (B:Board a p n)

theorem separate_iff (co:Nat.Coprime 2 (p*n)) (f:Idx (a+1) p→Point) :
    Cap (W (a+1)*p) (H (a+1)*(p*n)) f ↔
      Fixed (a+1) p f ∧ Separate (a+1) p f ∧ Inner (a+1) p n f := by
  have cop:Nat.Coprime 2 (p*(p*n)) := (Nat.Coprime.of_dvd_right (dvd_mul_right p n) co).mul_right co
  constructor
  · intro h
    let B:Board (a+1) p (p*n):=⟨f,h⟩
    exact ⟨B.fixed cop (by omega),⟨(B.decode cop (by omega) 0).1,
      fun d r=>(B.decode cop (by omega) (Single d r)).1⟩,((factor f co (by omega)).mp h).2⟩
  rintro ⟨h,s,inn⟩
  exact (factor f co (by omega)).mpr ⟨h.build s,inn⟩

theorem separate_sets (co:Nat.Coprime 2 (p*n)) (hn:0<n) :
    HasSet (2^(a+2)*p) (2^(2*(a+2)-1)*(p*n)) (2*(2^(a+2)*p)) ↔
    ∃ f:Idx (a+1) p→Point, Fixed (a+1) p f ∧ Separate (a+1) p f ∧ Inner (a+1) p n f := by
  have big:= (Nat.one_lt_pow (show a+2≠0 by omega) (by decide:1<2)).trans_le
    (Nat.le_mul_of_pos_right _ (Tree.prime p).pos)
  rw [hasSet_iff big (Nat.mul_pos (by positivity) (Nat.mul_pos (Tree.prime p).pos hn)),
    show 2*(a+2)-1=a+1+1+(a+1) by omega]
  exact exists_congr (separate_iff co)

#print axioms separate_iff
#print axioms separate_sets
end Torus.Paired.Braid
