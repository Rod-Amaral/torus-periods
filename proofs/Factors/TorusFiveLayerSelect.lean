import TorusFiveLayerLeaf

/-! Extracting compatible partial graphs. -/
namespace Torus.PrimeBudget
open Finset
open scoped Classical
variable {p a k j h m n c D z : ℕ} {S T : Finset (Fin k)} {f : Fin k → Point}

def funded (p a j D : ℕ) (f : Fin k → Point) (S : Finset (Fin k)) :=
  ∀ u ∈ S, (∑ i ∈ S.erase u, long p a (f u) (f i)) + D ≤ p^j*S.card

theorem portion (hp : p.Prime) (hj : j<a) (hD : 0<D)
    (rx : funded p a j D f S) (limit : p^j*S.card < (c+1)*D) (enough : c*z<S.card)
    (x : share p (fun i => (f i).1) j S) (y : share p (fun i => (f i).2) j S) :
    ∃ (A : Finset (Fin k)) (b : ℕ), A ⊆ S ∧ 0<b ∧ b*z<A.card ∧
      p^j*A.card < (b+1)*D ∧ funded p a j D f A ∧ share p (fun i => (f i).2) (j+1) A := by
  let d (i : Fin k) := (f i).2 % (p:ℤ)^(j+1)
  let I := S.image d
  let cell (r:ℤ) := S.filter fun i => d i=r
  let slots (r:ℤ) := p^j*(cell r).card / D
  have total : ∑ r∈I, (cell r).card = S.card :=
    (card_eq_sum_card_fiberwise (f:=d) (fun _ hi => mem_image_of_mem d hi)).symm
  have count : ∑ r∈I, slots r ≤ c := by
    have le : D*(∑ r∈I,slots r) ≤ p^j*S.card := by
      rw [←total,mul_sum,mul_sum]
      exact sum_le_sum fun r _ => Nat.mul_div_le _ _
    have a1 := le.trans_lt limit
    rw [mul_comm (c+1)] at a1
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left a1)
  obtain ⟨r,_,big⟩ : ∃ r∈I, slots r*z < (cell r).card := by
    by_contra! h
    have e := sum_le_sum h
    rw [total,←sum_mul] at e
    exact enough.not_ge (e.trans (Nat.mul_le_mul_right z count))
  let A := cell r
  have sub : A ⊆ S := filter_subset _ _
  have new : share p (fun i => (f i).2) (j+1) A := by
    intro u hu v hv
    apply Int.modEq_iff_dvd.mp
    exact (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
  have keep : funded p a j D f A := by
    intro u hu
    have pay := rx u (sub hu)
    rw [split_sum sub hu] at pay
    have fixed (v) (hv : v∈S \ A) : long p a (f u) (f v)=p^j := by
      obtain ⟨vs,va⟩ := mem_sdiff.mp hv
      apply lower hp hj (x u (sub hu) v vs) (y u (sub hu) v vs)
      intro e
      have g : d u=d v := Int.modEq_iff_dvd.mpr e
      exact va (mem_filter.mpr ⟨vs,g.symm.trans (mem_filter.mp hu).2⟩)
    rw [sum_congr rfl fixed,sum_const,smul_eq_mul,card_sdiff_of_subset sub,mul_comm,
      Nat.mul_sub] at pay
    omega
  obtain ⟨u,hu⟩ := card_pos.mp (Nat.zero_lt_of_lt big)
  refine ⟨A,slots r,sub,?_,big,?_,keep,new⟩
  · have l := keep u hu
    exact Nat.div_pos (by change D≤p^j*A.card;omega) hD
  rw [mul_comm (slots r+1)]
  exact Nat.lt_mul_div_succ _ hD

#print axioms portion
end Torus.PrimeBudget
