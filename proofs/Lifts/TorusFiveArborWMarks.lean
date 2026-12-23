import TorusFiveArborWBlocking
namespace Torus.Projection.Energy.Wronski
open Finset Polynomial
open scoped Classical
noncomputable section
variable {p a b k l d n r m i j : ℕ} [Fact p.Prime] {ι κ:Type}
local notation "F" => ZMod p
local notation "Poly" => Polynomial (ZMod p)


variable {w g:ZMod p→ZMod p→ℕ}

abbrev Marks (w:F→F→ℕ) := Σ z:F×F, Fin (w z.1 z.2)

theorem number (w:F→F→ℕ) : Fintype.card (Marks w)=mass w:=by
  simp [Marks,Fintype.card_sigma,Fintype.sum_prod_type,mass]

theorem column (w:F→F→ℕ) (t c:F) :
    (univ.filter fun i:Marks w=>i.1.2=t*i.1.1+c).card=scan w t c := by
  rw [card_filter,Fintype.sum_sigma,Fintype.sum_prod_type,scan]
  apply sum_congr rfl
  intro y _
  rw [sum_eq_single (t*y+c)]
  · simp
  · intro j _ N
    simp [N]
  simp

theorem height (w:F→F→ℕ) (c:F) :
    (univ.filter fun i:Marks w=>i.1.1=c).card=∑x,w c x := by
  rw [card_filter,Fintype.sum_sigma,Fintype.sum_prod_type]
  rw [sum_eq_single c]
  · simp
  · intro j _ N
    simp [N]
  simp

theorem remove (S:∀t c:F,scan w t c=l+g t c)
    (G:∀t:F,∑c,g t c=d) (Y:∀y:F,∃x,w y x=0) (small:2*d<p):l=0:=by
  have E:mass w=p*l+d:=by
    rw [←scan_sum w 0]
    simp only [S,sum_add_distrib,G,sum_const,card_univ,ZMod.card,smul_eq_mul]
  have C (y x:F):(∑t,g t (x-t*y))+(∑c,w y c)=d+p*w y x:=by
    have U:=beam w y x
    simp only [S,sum_add_distrib,sum_const,card_univ,ZMod.card,smul_eq_mul,E] at U
    omega
  have J (y:F):∑c,w y c≤d:=by
    obtain ⟨x,hx⟩:=Y y
    have U:=C y x
    rw [hx,mul_zero] at U
    omega
  apply blocking (s:=(univ:Finset (Marks w))) (x:=fun i=>i.1.2) (y:=fun i=>i.1.1) _ _ _ small
  · rw [card_univ,number,E]
  · intro t c
    rw [column,S]
    omega
  intro y
  rw [height]
  exact J y

end
end Torus.Projection.Energy.Wronski
