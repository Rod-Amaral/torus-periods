import TorusFiveDensityProduct
namespace Torus.Distribution
open Finset
variable {N Y K D d m p q r n t:ℕ} {S T:Finset ℕ}

theorem smooth_count (big:1<N) (pos:0<Y) (pow:Y^r≤N^K) (sub:S⊆upto N)
    (high:∀ m∈S,N≤m^2) (smooth:∀ m∈S,∀ p:ℕ,p.Prime → p∣m → p≤Y) :
    r*S.card≤8*K*N := by
  have g : N^S.card ≤ (∏ m∈S,m)^2 := by
    rw [←prod_const,←prod_pow]
    exact prod_le_prod high
  have u := Nat.le_of_dvd (Nat.pow_pos (Nat.factorial_pos Y)) (smooth_prod sub smooth)
  apply Nat.le_of_mul_le_mul_right _ pos
  apply (Nat.pow_le_pow_iff_right big).mp
  calc
    _ = (N^S.card)^(Y*r) := by rw [←pow_mul];congr 1;ring
    _ ≤ ((∏ m∈S,m)^2)^(Y*r) := Nat.pow_le_pow_left g _
    _ = ((∏ m∈S,m)^Y)^(2*r) := by rw [←pow_mul,←pow_mul];congr 1;ring
    _ ≤ (Y.factorial^(4*N))^(2*r) := Nat.pow_le_pow_left u _
    _ ≤ ((Y^Y)^(4*N))^(2*r) := Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.factorial_le_pow Y) _) _
    _ = (Y^r)^(8*N*Y) := by simp only [←pow_mul];congr 1;ring
    _ ≤ (N^K)^(8*N*Y) := Nat.pow_le_pow_left pow _
    _ = _ := by rw [←pow_mul];congr 1;ring

theorem small_count (length:D^2≤N) (pos:0<D) (sub:S⊆upto N)
    (small:∀ m∈S,m^2<N) : D*S.card≤N := by
  have T : S⊆upto (N/D) := by
    intro m hm
    refine mem_upto.mpr ⟨(mem_upto.mp (sub hm)).1,(Nat.le_div_iff_mul_le pos).mpr ?_⟩
    rcases le_total m D with lo|hi
    · exact (Nat.mul_le_mul_right D lo).trans (by rwa [←sq])
    exact (Nat.mul_le_mul_left m hi).trans (by rw [←sq];exact (small _ hm).le)
  have := card_le_card T
  rw [size_upto] at this
  exact (Nat.mul_le_mul_left D this).trans (Nat.mul_div_le N D)

theorem sparse (big:1<N) (pos:0<Y) (pow:Y^(8*K*D)≤N^K) (length:D^2≤N)
    (pd:0<D) (sub:S⊆upto N) (smooth:∀ m∈S,∀ p:ℕ,p.Prime → p∣m → p≤Y) (pk:0<K) :
    D*S.card ≤ 2*N := by
  have g := smooth_count big pos pow (filter_subset (fun m => N≤m^2) S |>.trans sub)
    (fun m h => (mem_filter.mp h).2) (fun m h => smooth m (mem_filter.mp h).1)
  rw [mul_assoc (8*K)] at g
  have l := Nat.le_of_mul_le_mul_left g (by omega : 0<8*K)
  have t := small_count length pd (filter_subset (fun m => ¬N≤m^2) S |>.trans sub)
    (fun m h => lt_of_not_ge (mem_filter.mp h).2)
  rw [←card_filter_add_card_filter_not (s:=S) (fun m => N≤m^2),mul_add]
  omega

#print axioms smooth_count
#print axioms sparse
end Torus.Distribution
