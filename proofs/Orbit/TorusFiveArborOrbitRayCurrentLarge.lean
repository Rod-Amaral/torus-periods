import TorusFiveArborOrbitRayCurrentSplit
namespace Torus.Duplex.Ridge.Current
open Finset
open scoped Classical
noncomputable section
variable {q k d n:ℕ} [Fact q.Prime]
local notation "K" => ZMod q
variable {S T:Finset (ZMod q)} {u v w a b c:ZMod q} {f g h:ZMod q→ZMod q}


variable {α:Type} {A:Finset α} {N:α→ℕ} {Z:α→Finset (ZMod q)}

omit [Fact q.Prime] in
theorem small (W:4000*lost A Z<q*q):40*(A\good A Z).card≤q:=by
  let f:=fun x=>q-(Z x).card
  have B:=Dawn.lower (A\good A Z) f (m:=q) («K»:=100)
    (fun x I=>by
      obtain ⟨H,J⟩:=mem_sdiff.mp I
      by_contra! h
      exact J (mem_filter.mpr ⟨H,h.le⟩))
  have C:∑x∈(A\good A Z),f x≤lost A Z:=
    sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _=>Nat.zero_le _)
  have E:40*(A\good A Z).card*q<q*q:=by rw [mul_assoc];omega
  exact (Nat.lt_of_mul_lt_mul_right E).le

theorem large (D:Data A T N Z) (W:4000*lost A Z<q*q):
    4*q≤5*(core A N Z).card:=by
  let B:=good A Z
  let C:=core A N Z
  have E:B⊆A:=filter_subset _ _
  have F:C⊆B:=filter_subset _ _
  have U:=D.size
  have V:=D.big
  have H:=small W
  rw [card_sdiff_of_subset E] at H
  have L:=D.room
  have G:=card_add_card_compl T
  rw [ZMod.card] at G
  obtain ⟨I,J⟩:=split D W
  have P:∀x∈B,2≤N x:=by
    intro x h
    obtain ⟨M,R⟩:=mem_filter.mp h
    have Q:=D.hit x M
    by_contra! z
    have O:=Q.trans (Nat.mul_le_mul_right T.card (show N x≤1 by omega))
    omega
  have A₁:2*C.card≤∑x∈C,N x:=by
    rw [mul_comm,←smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ (fun x h=>P x (F h))
  have A₂:3*(B\C).card≤∑x∈B\C,N x:=by
    rw [mul_comm,←smul_eq_mul]
    apply card_nsmul_le_sum
    intro x h
    obtain ⟨M,R⟩:=mem_sdiff.mp h
    have P₁:=P x M
    have P₂:N x≠2:=fun G=>R (mem_filter.mpr ⟨M,G⟩)
    omega
  have Z₀:∑x∈B,N x≤4*(Tᶜ).card:=
    (sum_le_sum_of_subset_of_nonneg E (fun _ _ _=>Nat.zero_le _)).trans L
  rw [←sum_sdiff F] at Z₀
  rw [card_sdiff_of_subset F] at A₂
  change 4*q≤5*C.card
  omega

end
end Torus.Duplex.Ridge.Current
