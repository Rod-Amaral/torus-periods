import TorusFiveBlockProject

namespace Torus.Block
open Pencil
variable {q a b c k p : ℕ} [Fact q.Prime]

theorem full (A : Seed q b c) (ha : 0<a) (hp : p.Prime) (odd : 2<p) (co : p.Coprime q)
    (many : 2*q^b ≤ p) (bk : b≤k) (room : p≤q^k) :
    tau (p*q^(b+a)) (p^2*q^(c+heightIndex q a+(k-1))) = 2*(p*q^(b+a)) := by
  have hq := Tree.prime q
  have kp : 0<k := by
    by_contra! e
    rw [show k=0 by omega,pow_zero] at room
    omega
  have low := index_le q ha
  obtain ⟨z,hz⟩ := attained q ha
  obtain ⟨h,hh⟩ := Nat.exists_eq_succ_of_ne_zero (show heightIndex q a≠0 by omega)
  rw [hh] at hz low ⊢
  rw [show c+(h+1)+(k-1)=c+(k+h) by omega]
  have co' := co.mul_left (co.pow_left 2)
  have hc := (co'.pow_right (b+a)).mul_right (co'.pow_right (c+(k+h)))
  obtain ⟨R,protect⟩ := Digits.localCap p 1 2 1 (2*q^b) hp (by decide)
    (by simpa using many) (by rw [cost,ite_eq_right odd.ne'])
  have pro : ∀ i j l, i≠j → i≠l → j≠l → Line p (p^2) (R i) (R j) (R l) →
      i.1≠j.1 ∧ i.1≠l.1 ∧ j.1≠l.1 :=
    fun i j l ij il jl L => protect i j l ij il jl (by simpa using L)
  let e := (Fintype.equivFinOfCardEq (α:=Idx q b p a) (n:=2*(p*q^(b+a))) (by
    simp only [Idx,Top,Fintype.card_prod,Fintype.card_fin,pow_one,pow_add]
    ring)).symm
  have pick (i : Fin (2*(p*q^(b+a)))) := glue hc (R (e i).1) (loc A k z (e i))
  choose f H using pick
  refine le_antisymm (tau_bound _ _) (le_tau (Nat.mul_pos hp.pos (Nat.pow_pos hq.pos)) ?_)
  refine ⟨f,?_⟩
  intro i j w ij iw jw L
  obtain ⟨a₁,a₂,a₃,a₄⟩ := H i
  obtain ⟨b₁,b₂,b₃,b₄⟩ := H j
  obtain ⟨c₁,c₂,c₃,c₄⟩ := H w
  obtain ⟨left,right⟩ := (split hc _ _ _).mp L
  exact forbid A hz low bk room pro (e.injective.ne ij) (e.injective.ne iw) (e.injective.ne jw)
    (line_congr a₃ a₄ b₃ b₄ c₃ c₄ right) (line_congr a₁ a₂ b₁ b₂ c₁ c₂ left)

#print axioms full
end Torus.Block
