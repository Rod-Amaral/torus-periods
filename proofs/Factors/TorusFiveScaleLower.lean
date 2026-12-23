import TorusFiveScalePowers
namespace Torus.Distribution
open Finset
open scoped Classical
variable {N Y K D d m p q r n t:ℕ} {S T:Finset ℕ}

theorem scale_frequency (pr:∀ p∈S,p.Prime) (sub:S⊆upto N)
    (pn:0<N) (pd:0<D) (large:D≤d) (big:128*d*N≤4*mass S N) :
    D*((upto N).filter (fun m => score S m<8*d)).card≤N := by
  let L := ((upto N).filter (fun m => score S m<8*d)).card
  have high : 4*(8*d)*N≤mass S N := by
    rw [←mul_assoc 4, mul_assoc (4*8)]
    rw [mul_assoc] at big
    omega
  have low : 8*D*N≤mass S N :=
    (Nat.mul_le_mul_right N ((Nat.mul_le_mul_left 8 large).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0<4)))).trans high
  have v := lower_tail pr sub high ((Nat.mul_pos (Nat.mul_pos (by decide:0<8) pd) pn).trans_le low)
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0<8) pn)
  change 8*N*(D*L)≤8*N*N
  calc
    _ = L*(8*D*N) := by ring
    _ ≤ L*mass S N := Nat.mul_le_mul_left _ low
    _ ≤ 8*N^2 := v
    _ = _ := by ring

theorem lower_scale (pd:1<D) (pk:0<K) (hi:scaleTop (130*(K*D))≤N)
    (sub:T⊆upto N) (slow:∀ m∈T,exactFormula m≤m^K) : D*T.card≤4*N := by
  classical
  have large := Nat.le_mul_of_pos_left D pk
  obtain ⟨length,l,g⟩ := power_ready pd large hi
  have pn : 1<N := (pd.trans_le (Nat.le_pow (by decide:0<2))).trans_le length
  obtain ⟨S,prop,big⟩ := many pd l
  have good : ∀ p∈S,p.Prime ∧ D<p := fun _ h => ⟨(prop _ h).1,(prop _ h).2.1⟩
  have incl : S⊆upto N := fun _ h => mem_upto.mpr ⟨(prop _ h).1.pos,(prop _ h).2.2.trans l⟩
  have lim := scale_frequency (fun _ h => (prop _ h).1) incl (by omega) (by omega) large big
  rw [←mul_assoc 8] at lim
  have u : S.sup id ≤ D^(32^(128*(K*D))) := Finset.sup_le fun _ h => (prop _ h).2.2
  have far : (12*(D+S.sup id)+4)^(8*K*D)≤N := by
    rw [mul_assoc 8]
    exact (Nat.pow_le_pow_left (by omega) _).trans g
  let live (m:ℕ) := 8*K*D≤score S m
  let V := T.filter live
  have few : D*(T.filter (fun m => ¬live m)).card ≤ N := by
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) lim
    intro m hm
    exact mem_filter.mpr ⟨sub (mem_filter.mp hm).1,lt_of_not_ge (mem_filter.mp hm).2⟩
  have sq : D*(V.filter (fun m => ¬NoSquare D m)).card≤N :=
    sq_count (by omega) (fun _ hm => sub (mem_filter.mp (mem_filter.mp hm).1).1)
      (fun _ hm => (mem_filter.mp hm).2)
  have rest : D*(V.filter (NoSquare D)).card≤2*N :=
    limited pd good pk pn length far
      (fun _ hm => sub (mem_filter.mp (mem_filter.mp hm).1).1)
      (fun _ hm => slow _ (mem_filter.mp (mem_filter.mp hm).1).1)
      (fun _ hm => (mem_filter.mp (mem_filter.mp hm).1).2) (fun _ hm => (mem_filter.mp hm).2)
  rw [←card_filter_add_card_filter_not (s:=T) live,mul_add]
  change D*V.card+_≤_
  rw [←card_filter_add_card_filter_not (s:=V) (NoSquare D),mul_add]
  omega

theorem small_rare (pd:1<D) (pk:0<K) (hi:scaleTop (130*(K*D))≤N) :
    D*(exceptional K N).card≤4*N :=
  lower_scale pd pk hi (filter_subset _ _) (fun _ h => (exceptional_iff.mp h).2.2)

#print axioms small_rare
end Torus.Distribution
