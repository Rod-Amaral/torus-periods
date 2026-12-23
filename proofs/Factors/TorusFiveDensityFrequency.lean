import TorusFiveDensityMoment
namespace Torus.Distribution
open Finset
variable {N Y K D d m p q r n t:ℕ} {S T:Finset ℕ}

theorem frequency (D r:ℕ) (pd:1<D) (large:D≤r) :
    ∃ S:Finset ℕ,(∀ p∈S,p.Prime ∧ D<p) ∧
      ∃ M:ℕ,∀ N:ℕ,M≤N → D*((upto N).filter (fun m => score S m<r)).card≤N := by
  obtain ⟨S,good,w⟩ := mass_blocks D pd (8*r)
  let M := ∏ p∈S,p
  have pm : 0<M := prod_pos (fun p h => (good p h).1.pos)
  refine ⟨S,good,M,?_⟩
  intro N hn
  let V := (N/M+1)*M
  have nle : N≤V := by
    unfold V
    rw [Nat.succ_mul]
    exact (Nat.lt_div_mul_add pm).le
  have vle : V≤2*N := by
    unfold V
    rw [Nat.succ_mul]
    have := Nat.div_mul_le_self N M
    omega
  have pv := pm.trans_le (hn.trans nle)
  have dv : ∀ p∈S,p∣V :=
    fun p h => dvd_mul_of_dvd_right (dvd_prod_of_mem (fun v => v) h) _
  have g := w V dv
  have high : 4*r*V≤mass S V := by
    rw [mul_assoc] at g ⊢
    omega
  have ht := Nat.mul_pos (Nat.mul_pos (by decide : 0<4) (by omega : 0<r)) pv
  let B (n:ℕ) := (upto n).filter (fun m => score S m<r)
  have lim : (B V).card*mass S V≤2*V^2 :=
    variance_bound (fun p h => (good p h).1) dv high (ht.trans_le high)
  have h : 2*D*(B V).card≤V := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (by decide : 0<2) pv)
    calc
      _ = (B V).card*(4*D*V) := by ring
      _ ≤ (B V).card*mass S V := Nat.mul_le_mul_left _
        ((Nat.mul_le_mul_right V (Nat.mul_le_mul_left 4 large)).trans high)
      _ ≤ 2*V^2 := lim
      _ = _ := by ring
  have sub : B N ⊆ B V := by
    intro m hm
    simp only [B,mem_filter,mem_upto] at hm ⊢
    exact ⟨⟨hm.1.1,hm.1.2.trans nle⟩,hm.2⟩
  have b := (Nat.mul_le_mul_left (2*D) (card_le_card sub)).trans (h.trans vle)
  rw [mul_assoc] at b
  exact Nat.le_of_mul_le_mul_left b (by decide)

#print axioms frequency
end Torus.Distribution
