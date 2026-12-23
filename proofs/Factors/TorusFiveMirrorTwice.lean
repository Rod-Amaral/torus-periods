import TorusFiveMirrorReflect
namespace Torus.Mirror
open Finset
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime]
local notation "Q" => ZMod q
local notation "P" => ZMod p

theorem extend_affine {a b c d : Q} {i j : Q} (big : 3<q)
    (e : ∀ x:Q, x≠i → x≠j → a+b*x=c+d*x) : ∀ x:Q, a+b*x=c+d*x := by
  have count : 1<((univ.erase i).erase j).card := by
    have m := card_erase_add_one (mem_univ i)
    rw [card_univ,ZMod.card] at m
    by_cases ne : j=i
    · simp [ne,card_erase_of_mem,ZMod.card]
      omega
    have g := card_erase_add_one (show j∈univ.erase i by simp [ne])
    omega
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp count
  simp only [mem_erase,mem_univ,and_true] at hx hy
  have u := e x hx.2 hx.1
  have v := e y hy.2 hy.1
  have bd : b=d := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination u-v
  intro t
  linear_combination u + (t-x)*bd

theorem no_action (big : 3<q) (odd : 3<p) (g : Q→P)
    (inj : Function.Injective g) (skip : ∀ i, g i≠1)
    {i j : Q} (first : 2*g i=1) (second : 4*g j=1)
    {a b c d : Q}
    (two : ∀ x:Q, x≠i → g (a+b*x)=2*g x)
    (four : ∀ x:Q, x≠j → g (c+d*x)=4*g x) : False := by
  have nz := RowGraph.two_ne (p:=p) (by omega)
  have ij : i≠j := by
    intro e
    rw [←e] at second
    have bad : (1:P)=0 := by linear_combination second-2*first
    exact one_ne_zero bad
  have eq (x:Q) (xi : x≠i) (xj : x≠j) : (a+b*a)+b^2*x=c+d*x := by
    have m : a+b*x≠i := by
      intro e
      have ex := two x xi
      rw [e] at ex
      apply xj
      apply inj
      apply mul_left_cancel₀ (pow_ne_zero 2 nz)
      linear_combination first - second - 2*ex
    rw [show (a+b*a)+b^2*x=a+b*(a+b*x) by ring]
    apply inj
    rw [two _ m,two _ xi,four _ xj]
    ring
  have e := extend_affine big eq i
  have r : g (a+b*(a+b*i))=2 := by
    rw [show a+b*(a+b*i)=(a+b*a)+b^2*i by ring,e,four _ ij]
    linear_combination 2*first
  by_cases fixed : a+b*i=i
  · rw [fixed,fixed] at r
    apply three_ne odd
    linear_combination first-2*r
  rw [two _ fixed] at r
  exact skip _ (mul_left_cancel₀ nz (by rwa [mul_one]))

#print axioms no_action
end Torus.Mirror
