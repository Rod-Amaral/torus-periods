import TorusFivePeakReach
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d:ℕ} {f:ℕ→ZMod p}

theorem Tint.three_price (ha:0<a) (ho:2<p) (v:Tint p (a+4) (d+2) z f)
    (h:Feasible p (a+4) n z) (w:Moves p (a+4) f)
    (b:∀ i j:F, First p (a+1) (f ∘ put i ∘ put j)) :
    heightIndex p (a+1)+d+6≤n := by
  have g : heightIndex p (a+1)+1≤heightIndex p (a+2) :=
    index_grows p (a:=a+1) (by omega)
  have g' : heightIndex p (a+2)+1≤heightIndex p (a+3) :=
    index_grows p (a:=a+2) (by omega)
  by_cases e:∀ i:F, First p (a+2) (f ∘ put i)
  · have c := v.two_price (a:=a+1) (d:=d+1) (by omega) h w e
    rw [show a+1+1=a+2 by omega] at c
    omega
  push Not at e
  obtain ⟨i,hi⟩ := e
  rw [frozen_iff] at hi
  push Not at hi
  obtain ⟨j,hj⟩ := hi
  obtain ⟨A,B,ne,x,y⟩ := (b i j).both hj
  by_contra! no
  obtain ⟨C,tr⟩ := v.reach (i:=i) (j:=j) ho h (by omega) ne x y
  have c := tr.height (d:=d) ha v h
  omega

theorem Tint.diff (v:Tint p a d z f)
    {x y:ℕ} (hx:x<p^a) (hy:y<p^a) :
    f x=f y ↔ (p:ℤ)^(d+1) ∣ z y-z x := by
  rw [(v x hx y hy).dvd_iff,pow_succ,
    mul_dvd_mul_iff_left (pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p).ne_zero)),
    ←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
  simp

theorem Tint.moves (v:Tint p a d z f) (c:¬Prefix p a (d+1) z) : Moves p a f := by
  unfold Prefix at c
  push Not at c
  obtain ⟨x,hx,y,hy,no⟩ := c
  exact ⟨x,hx,y,hy,fun e => no ((v.diff hx hy).mp e)⟩

#print axioms Tint.three_price
end Torus.Pencil
