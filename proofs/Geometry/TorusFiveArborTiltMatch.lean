import TorusFiveCrossSelect
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

/-- Each linear choice of a column, including every tilt, selects k indices. -/
def Balanced (d k:ℕ) (f:ι→Point) (V:Finset ι):Prop:=
  ∀ t y c:ℤ,(∑ i∈V, if (f i).1-c ≡ t*((f i).2-y) [ZMOD d] then 1 else 0 : ℕ)=k

theorem Balanced.total (B:Balanced d k f V) (y c:ℤ):
    (∑ i∈V,hits d ((f i).1-c) ((f i).2-y))=d*k:=by
  unfold hits
  rw [sum_comm]
  exact (sum_congr rfl (fun t _=>B t.val y c)).trans (by simp)

theorem Balanced.next_digit (hp : p.Prime) (B:Balanced (p^a) k f V)
    {u:ι} (hu:u∈V) (x : ℤ) {j : ℕ} (hj : j < a)
    (hx : (p:ℤ)^j ∣ (f u).1 - x) :
    ∃ i∈V, (p:ℤ)^(j+1) ∣ (f i).1-x ∧ (p:ℤ)^(j+1) ∣ (f i).2-(f u).2 := by
  by_contra! h
  have hd : 0 < p^a := Nat.pow_pos hp.pos
  have less (i) (mi:i∈V) :
      hits (p^a) ((f i).1-x) ((f i).2-(f u).2) ≤
      hits (p^a) ((f i).1-(f u).1) ((f i).2-(f u).2) := by
    rw [hits_eq hd,hits_eq hd]
    split
    next hi =>
      let y := (f i).2-(f u).2
      obtain ⟨e,_,he⟩ := (Nat.dvd_prime_pow hp).mp
        (Int.ofNat_dvd.mp (Int.gcd_dvd_right y (p^a : ℕ)))
      have le : e ≤ j := by
        by_contra! gt
        have d : (p:ℤ)^(j+1) ∣ ↑(y.gcd (p^a : ℕ)) := by
          rw [he, Nat.cast_pow]
          exact pow_dvd_pow _ gt
        exact h i mi (d.trans hi) (d.trans (Int.gcd_dvd_left _ _))
      have ht : (↑(y.gcd (p^a : ℕ)) : ℤ) ∣ (f u).1-x := by
        rw [he,Nat.cast_pow]
        exact (pow_dvd_pow _ le).trans hx
      have hh := dvd_sub hi ht
      rw [sub_sub_sub_cancel_right] at hh
      simp only [hh,↓reduceIte,le_refl]
    · exact Nat.zero_le _
  have lt : hits (p^a) ((f u).1-x) ((f u).2-(f u).2) <
      hits (p^a) ((f u).1-(f u).1) ((f u).2-(f u).2) := by
    have nd : ¬ (↑(p^a:ℕ):ℤ) ∣ (f u).1-x := by
      rw [Nat.cast_pow]
      exact fun q => h u hu ((pow_dvd_pow _ hj).trans q) (by simp)
    rw [sub_self,sub_self,hits_self hd,hits_self hd]
    simp only [nd,↓reduceIte,dvd_zero]
    exact hd
  have bad := Finset.sum_lt_sum less ⟨u,hu,lt⟩
  rw [B.total,B.total] at bad
  exact lt_irrefl _ bad

/-- At full size, a change in x at digit j can be matched while retaining
the first j+1 digits of y. All higher digits of x can be specified too. -/
theorem Balanced.match_row (hp : p.Prime) (B:Balanced (p^a) k f V)
    {u:ι} (hu:u∈V) (x : ℤ) {j : ℕ} (hj : j < a)
    (hx : (p:ℤ)^j ∣ (f u).1 - x) :
    ∃ i∈V, (p:ℤ)^a ∣ (f i).1-x ∧ (p:ℤ)^(j+1) ∣ (f i).2-(f u).2 := by
  suffices more : ∀ t, j+1 ≤ t → t ≤ a →
      ∃ i∈V, (p:ℤ)^t ∣ (f i).1-x ∧ (p:ℤ)^(j+1) ∣ (f i).2-(f u).2 from more a hj le_rfl
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => B.next_digit hp hu x hj hx
  | succ t ht ih =>
    intro hta
    obtain ⟨v,mv,hv,hy⟩ := ih (by omega)
    obtain ⟨w,mw,hw,hwy⟩ := B.next_digit hp mv x hta hv
    refine ⟨w,mw,hw,?_⟩
    simpa only [sub_add_sub_cancel] using
      dvd_add ((pow_dvd_pow (p:ℤ) (show j+1 ≤ t+1 by omega)).trans hwy) hy

#print axioms Balanced.match_row

end Torus.Projection
