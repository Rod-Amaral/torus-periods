import TorusFivePeakTrail
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d k t:ℕ} {i l A:ZMod p} {f:ℕ→ZMod p}

def Moves (p a:ℕ) (f:ℕ→ZMod p) :=
  ∃ x<p^a, ∃ y<p^a, f x≠f y

def First (p a:ℕ) (f:ℕ→ZMod p) :=
  ∀ i:ZMod p, ∀ x<p^a, f (put i x)=f (put i 0)

theorem breakdown {x:ℕ} (hx:x<p^(a+1)) :
    ∃ i:F, ∃ y<p^a, x=put i y := by
  refine ⟨x,x/p,(Nat.div_lt_iff_lt_mul (prime p).pos).mpr (by rwa [←pow_succ]),?_⟩
  simp [put,ZMod.val_natCast,Nat.mod_add_div]

theorem First.shift (v:First p a f) (w:Moves p (a+1) f)
    : ∃ i l:F, f (put i 0)≠f (put l 0) := by
  obtain ⟨x,hx,y,hy,ne⟩ := w
  obtain ⟨i,u,hu,rfl⟩ := breakdown hx
  obtain ⟨l,s,hs,rfl⟩ := breakdown hy
  exact ⟨i,l,by rwa [←v i u hu,←v l s hs]⟩

theorem frozen_iff : First p a f ↔ ∀ i:F, ¬Moves p a (f ∘ put i) := by
  constructor
  · rintro b i ⟨x,hx,y,hy,ne⟩
    exact ne ((b i x hx).trans (b i y hy).symm)
  exact fun b i x hx => Classical.byContradiction fun ne =>
    b i ⟨x,hx,0,Nat.pow_pos (prime p).pos,ne⟩

theorem First.both (b:First p (a+1) f) (w:Moves p (a+2) f) :
    ∃ A B:F, A≠B ∧ Trail p a A 0 f ∧ Trail p a B 0 f := by
  obtain ⟨i,l,v⟩ := b.shift w
  have li : l≠i := by rintro rfl;exact v rfl
  exact ⟨_,_,v,.fork v li (b i) (b l),.fork v.symm li.symm (b l) (b i)⟩

theorem Tint.two_price (ha:0<a) (v:Tint p (a+3) (d+1) z f)
    (h:Feasible p (a+3) n z) (w:Moves p (a+3) f)
    (b:∀ i:F, First p (a+1) (f ∘ put i)) :
    heightIndex p (a+1)+d+4≤n := by
  by_cases c : First p (a+2) f
  · obtain ⟨_,_,_,x,_⟩ := c.both w
    have ex := x.height (d:=d+1) (Nat.succ_pos a) v h
    rw [Nat.succ_eq_add_one] at ex
    have := index_grows (p:=p) (a:=a+1) (by omega)
    omega
  rw [frozen_iff] at c
  push Not at c
  obtain ⟨i,r⟩ := c
  obtain ⟨A,B,ne,s,t⟩ := (b i).both r
  let l := i+1
  have li : l≠i := by simp [l]
  have pos := Nat.pow_pos (prime p).pos (n:=a+2)
  have e : ∃ C:F, Trail p a C 1 f := by
    by_cases q:f (put l 0)=A
    · exact ⟨B,.up li pos (q.symm ▸ ne) t⟩
    exact ⟨A,.up li pos q s⟩
  obtain ⟨C,u⟩ := e
  have := u.height (d:=d) ha v h
  omega

#print axioms Tint.two_price
end Torus.Pencil
